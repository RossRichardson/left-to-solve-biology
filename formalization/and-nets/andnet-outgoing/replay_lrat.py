"""Rebuild each canonical AND-network SAT case and check its LRAT proof.

The development runner accepts a CaDiCaL executable for generating proofs
and cake_lpr for verification. With --read-proofs it only uses cake_lpr.
The DIMACS generator and proof archive handling require the standard library.
"""

import argparse
import gzip
import hashlib
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from sat_root_cases import assumptions_for, instance


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_case(cnf_path, proof_path, archive, name, args):
    started = time.monotonic()
    if args.read_proofs:
        with gzip.open(archive, "rb") as compressed, proof_path.open("wb") as proof:
            shutil.copyfileobj(compressed, proof)
    else:
        solver = subprocess.run(
            [args.cadical, "-q", "-t", "120", "--lrat", str(cnf_path), str(proof_path)],
            text=True, capture_output=True, timeout=125,
        )
        if solver.returncode != 20 or "s UNSATISFIABLE" not in solver.stdout.splitlines():
            raise RuntimeError(f"{name} solver exit {solver.returncode}: {solver.stdout}{solver.stderr}")
    checking = time.monotonic()
    checker = subprocess.run(
        [args.cake_lpr, str(cnf_path), str(proof_path)],
        text=True, capture_output=True, timeout=60,
    )
    if checker.returncode != 0 or "s VERIFIED UNSAT" not in checker.stdout.splitlines():
        raise RuntimeError(f"{name} checker exit {checker.returncode}: {checker.stdout}{checker.stderr}")
    finished = time.monotonic()
    print(f"{name} VERIFIED UNSAT, {checking - started:.2f}s generation, "
          f"{finished - checking:.2f}s check, {proof_path.stat().st_size} bytes, "
          f"cnf {digest(cnf_path)}, lrat {digest(proof_path)}", flush=True)
    if archive is not None and not args.read_proofs:
        with proof_path.open("rb") as proof, archive.open("wb") as target:
            with gzip.GzipFile(filename="", fileobj=target, mode="wb", compresslevel=4, mtime=0) as compressed:
                shutil.copyfileobj(proof, compressed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=range(3, 10))
    parser.add_argument("--cake-lpr", required=True, type=Path)
    parser.add_argument("--cadical", type=Path)
    parser.add_argument("--read-proofs", type=Path)
    parser.add_argument("--save-proofs", type=Path)
    parser.add_argument("--degrees", type=int, nargs="+")
    parser.add_argument("--disjoint-positive-descendants", action="store_true")
    args = parser.parse_args()
    if (args.read_proofs is None) == (args.cadical is None):
        parser.error("Specify one of --cadical and --read-proofs")
    if args.read_proofs and args.save_proofs:
        parser.error("--read-proofs and --save-proofs are exclusive")
    degrees = args.degrees if args.degrees is not None else range(2, args.n)
    if sorted(set(degrees)) != sorted(degrees) or any(not 2 <= d < args.n for d in degrees):
        parser.error("Degrees must be distinct integers from 2 through n-1")
    if args.save_proofs:
        args.save_proofs.mkdir(parents=True, exist_ok=True)
    archive_dir = args.read_proofs or args.save_proofs

    start = time.monotonic()
    checked = 0
    with tempfile.TemporaryDirectory(prefix="andnet-lrat-") as directory:
        scratch = Path(directory)
        cnf_path = scratch / "case.cnf"
        for degree in degrees:
            for inside in (True, False):
                if not inside and degree + 1 == args.n:
                    continue
                cnf, literal, cases = instance(
                    args.n, degree, inside, faces=3, fixed_faces=2, source_escape=True,
                    disjoint_positive_descendants=args.disjoint_positive_descendants,
                )
                for index, case in enumerate(cases):
                    name = f"n{args.n}-{degree}-{'in' if inside else 'out'}-{index:02}"
                    cnf.to_file(cnf_path, assumptions_for(args.n, literal, case))
                    proof_path = scratch / f"{name}.lrat"
                    archive = archive_dir / f"{name}.lrat.gz" if archive_dir is not None else None
                    check_case(cnf_path, proof_path, archive, name, args)
                    proof_path.unlink()
                    checked += 1
    print(f"Verified {checked} cases for n={args.n}, "
          f"root degrees {','.join(map(str, degrees))}, {time.monotonic() - start:.2f}s total", flush=True)


if __name__ == "__main__":
    main()
