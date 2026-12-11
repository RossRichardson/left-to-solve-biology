"""Generate one grouped order-ten CNF and check its streamed binary LRAT."""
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
SOURCE = BASE / "source"
LOGS = BASE / "logs"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(degree, position, cadical, cake, limit, root_range):
    key = f"d{degree}-{position}"
    if root_range:
        key += f"-r{root_range[0]}-{root_range[1]}"
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="andnet-n10-independent-") as folder:
        cnf = Path(folder) / f"{key}.cnf"
        command = [sys.executable, "-B", str(SOURCE / "sat_face_cases.py"),
                   "10", str(degree), position, "--short-cycles", "4"]
        if degree in (5, 6):
            command.append("--anchor-order")
        if root_range:
            command.extend(["--root-range", *map(str, root_range)])
        command.extend(["--dimacs", str(cnf)])
        output = subprocess.run(command, capture_output=True, text=True, check=True).stdout
        (LOGS / (key + ".gen.log")).write_text(output)
        with cnf.open() as stream:
            header = stream.readline().split()
        record = {
            "degree": degree,
            "position": position,
            "root_range": root_range,
            "cases": int(output.split()[0]),
            "variables": int(header[-2]),
            "clauses": int(header[-1]),
            "generation_s": round(time.monotonic() - started, 2),
            "cnf_sha256": digest(cnf),
            "cnf_bytes": cnf.stat().st_size,
            "solver_time_limit_s": limit,
        }

        hashpath = Path(folder) / "digest.json"
        env = {**os.environ, "ANDNET_CADICAL": str(cadical), "ANDNET_DIGEST": str(hashpath)}
        command = [sys.executable, "-B", str(SOURCE / "check_streamed_lrat.py"),
                   str(cnf), "--cadical", str(BASE / "hash_cadical.py"),
                   "--cake-lpr", str(cake), "--seconds", str(limit)]
        verify_start = time.monotonic()
        proof = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
        logfile = LOGS / (key + ".verify.log")
        logfile.write_text(proof.stdout)
        record.update({
            "check_s": round(time.monotonic() - verify_start, 2),
            "status": "VERIFIED UNSAT" if proof.returncode == 0 else "unverified",
            "check_exit": proof.returncode,
            "stdout_sha256": digest(logfile),
            "lrat": json.loads(hashpath.read_text()) if hashpath.exists() else None,
            "total_s": round(time.monotonic() - started, 2),
        })
        (LOGS / (key + ".json")).write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record), flush=True)
        return proof.returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("position", choices=("inside", "outside"))
    parser.add_argument("--seconds", type=int, required=True)
    parser.add_argument("--cadical", required=True, type=Path)
    parser.add_argument("--cake-lpr", type=Path, required=True)
    parser.add_argument("--root-range", nargs=2, type=int)
    options = parser.parse_args()
    sys.exit(run(options.degree, options.position, options.cadical.resolve(),
                 options.cake_lpr.resolve(), options.seconds, options.root_range))
