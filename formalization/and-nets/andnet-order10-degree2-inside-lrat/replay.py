"""Generate and independently check a single inclusive range of degree-two inside rows."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
LOGS = BASE / "logs"
ENCODER = BASE / "source" / "andnet-order10-sat-refinement" / "run_range.py"


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--seconds", type=int, required=True)
    parser.add_argument("--cadical", type=Path, required=True)
    parser.add_argument("--cake-lpr", type=Path, required=True)
    args = parser.parse_args()
    if not 5 <= args.first <= args.last <= 12:
        parser.error("row indices must both lie between 5 and 12")
    name = f"d2-inside-r{args.first:02}-{args.last:02}"
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="andnet-d2-inside-") as temp:
        folder = Path(temp)
        cnf = folder / (name + ".cnf")
        hashpath = folder / "proof.json"
        env = {**os.environ, "ANDNET_CADICAL": str(args.cadical.resolve()),
               "ANDNET_DIGEST": str(hashpath)}
        generator = [sys.executable, "-B", str(ENCODER), "10", "2", "inside",
                     "--row-start", str(args.first), "--row-end", str(args.last),
                     "--dimacs-only", str(cnf)]
        result = subprocess.run(generator, env=env, capture_output=True, text=True, check=True)
        (LOGS / (name + ".gen.log")).write_text(result.stdout)
        metadata = json.loads(result.stdout.splitlines()[-1])
        assert metadata["event"] == "dimacs" and metadata["sha256"] == sha256(cnf)
        with cnf.open() as src:
            header = src.readline().split()
        assert header[:2] == ["p", "cnf"] and int(header[3]) == metadata["clauses"]
        checked_at = time.monotonic()
        job = [sys.executable, "-B", str(BASE / "source" / "check_streamed_lrat.py"),
               str(cnf), "--cadical", str(BASE / "hash_cadical.py"),
               "--cake-lpr", str(args.cake_lpr.resolve()), "--seconds", str(args.seconds)]
        verification = subprocess.run(job, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True)
        log = LOGS / (name + ".verify.log")
        log.write_text(verification.stdout)
        record = {"first": args.first, "last": args.last, "cases": metadata["cases"],
                  "variables": int(header[2]), "clauses": metadata["clauses"],
                  "cnf_sha256": metadata["sha256"], "cnf_bytes": cnf.stat().st_size,
                  "generation_s": round(checked_at-started, 2), "limit_s": args.seconds,
                  "status": "VERIFIED UNSAT" if verification.returncode == 0 else "unverified",
                  "check_exit": verification.returncode, "stdout_sha256": sha256(log),
                  "check_s": round(time.monotonic()-checked_at, 2),
                  "lrat": json.loads(hashpath.read_text()) if hashpath.exists() else None}
        (LOGS / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record), flush=True)
        return verification.returncode


if __name__ == "__main__":
    sys.exit(main())
