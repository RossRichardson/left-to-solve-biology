"""Check that the degree 6–10 checker receipts cover the exact canonical key set."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "andnet-order10"))
from audit_coverage import canonical_cases

N = 11
DEGREES = range(6, 11)
POSITIONS = ("inside", "outside")


def covered_cases(generation_log):
    start, dimacs = map(json.loads, generation_log.read_text().splitlines())
    args = start["args"]
    degree, position = args["degree"], args["position"]
    if (start["event"], dimacs["event"]) != ("start", "dimacs"):
        raise ValueError(f"{generation_log}: expected start and DIMACS records")
    if args["n"] != N or degree not in DEGREES or position not in POSITIONS:
        raise ValueError(f"{generation_log}: unexpected dimension, degree or position")

    cases = {
        (degree, position, row, face, state)
        for (row, face), state in canonical_cases(degree, position, n=N).items()
        if args["row_start"] <= row <= args["row_end"]
        and args["face_start"] <= face
        and (args["face_end"] is None or face <= args["face_end"])
    }
    if not cases or len(cases) != start["selected"] or len(cases) != dimacs["cases"]:
        raise ValueError(f"{generation_log}: case count does not match canonical range")

    name = generation_log.name.removesuffix(".gen.log")
    verify_log = generation_log.with_name(f"{name}.verify.log")
    receipt = verify_log.read_text().partition("\n")[0]
    expected_suffix = f"cnf sha256 {dimacs['sha256']}"
    if "s VERIFIED UNSAT," not in receipt or not receipt.endswith(expected_suffix):
        raise ValueError(f"{verify_log}: expected a VERIFIED UNSAT receipt for the generated CNF")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="?", type=Path, default=ROOT / "certificates")
    args = parser.parse_args()

    expected = {
        (degree, position, row, face, state)
        for degree in DEGREES
        for position in POSITIONS
        for (row, face), state in canonical_cases(degree, position, n=N).items()
    }
    logs = sorted(args.receipts.glob("*.gen.log"))
    checked = set()
    for generation_log in logs:
        cases = covered_cases(generation_log)
        overlap = checked & cases
        if overlap:
            raise ValueError(f"{generation_log}: duplicate canonical case {min(overlap)}")
        checked.update(cases)

    if checked != expected:
        missing = expected - checked
        extra = checked - expected
        raise ValueError(f"canonical coverage mismatch: {len(missing)} missing, {len(extra)} extra")
    print(f"{len(logs)} independent receipts cover {len(checked)} distinct canonical cases")


if __name__ == "__main__":
    main()
