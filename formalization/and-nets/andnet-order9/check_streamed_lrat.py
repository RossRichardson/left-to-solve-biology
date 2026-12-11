"""Generate a binary LRAT trace and stream it directly into cake_lpr."""

import argparse
import hashlib
import os
import subprocess
import tempfile
import time
from pathlib import Path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cnf", type=Path)
    parser.add_argument("--cadical", type=Path, required=True)
    parser.add_argument("--cake-lpr", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=360)
    args = parser.parse_args()
    with args.cnf.open("rb") as formula:
        sha = hashlib.file_digest(formula, "sha256").hexdigest()
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="andnet-stream-") as directory:
        pipe = Path(directory) / "proof.lrat"
        os.mkfifo(pipe)
        checker = subprocess.Popen(
            [args.cake_lpr.resolve(), args.cnf.resolve(), pipe],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        try:
            solver = subprocess.run(
                [args.cadical.resolve(), "-q", "-t", str(args.seconds), "--lrat",
                 args.cnf.resolve(), pipe],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                timeout=args.seconds + 30,
            )
            if solver.returncode != 20 or "s UNSATISFIABLE" not in solver.stdout.splitlines():
                raise RuntimeError(f"CaDiCaL exited {solver.returncode}: {solver.stdout}")
            report, _ = checker.communicate(timeout=60)
            if checker.returncode != 0 or "s VERIFIED UNSAT" not in report.splitlines():
                raise RuntimeError(f"cake_lpr exited {checker.returncode}: {report}")
            print(f"{args.cnf.name}: s VERIFIED UNSAT, {time.monotonic() - start:.2f}s, "
                  f"cnf sha256 {sha}", flush=True)
        finally:
            if checker.poll() is None:
                checker.terminate()
                try:
                    checker.communicate(timeout=5)
                except subprocess.TimeoutExpired:
                    checker.kill()
                    checker.communicate()


if __name__ == "__main__":
    main()
