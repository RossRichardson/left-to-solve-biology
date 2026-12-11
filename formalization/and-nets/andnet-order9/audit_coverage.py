"""Check the case split against brute-force face states and merge solver logs."""

import argparse
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "andnet-outgoing"))
from sat_face_cases import face_cases
from sat_root_cases import second_row_cases


N = 9
TEXT_CASE = re.compile(r"degree (\d+) case (\d+) v (\d+) p (\d+) q (\d+)")
SAT_CASE = re.compile(r"row (\d+) face (\d+) state (\d+): (UNSAT|UNKNOWN), .*")
NATIVE_DONE = re.compile(
    r"completed case (\d+) degree (\d+), group representative (\d+), p=(\d+), q=(\d+), .*"
)


def row_key(case):
    second, negative, pos, _splits = case
    return second, int(pos), sum(1 << i for i in negative)


def face_key(state, case):
    second, _negative, _pos, (_inside, outside) = case
    return (state >> second & 1, *(sum(state >> j & 1 for j in group) for group in outside))


def check_faces(degree, case):
    second, negative, pos, _splits = case
    clamped = (1 << (degree + 1)) - 1
    negative_mask = sum(1 << i for i in negative)
    expected = set()
    for state in range(1, 1 << N):
        if state & clamped:
            continue
        if bool(state >> second & 1) == (not pos and not state & negative_mask):
            expected.add(face_key(state, case))
    actual = [state for state, _ in face_cases(degree, case)]
    keys = [face_key(state, case) for state in actual]
    if len(keys) != len(set(keys)) or set(keys) != expected:
        raise ValueError(f"Anchor coverage differs at degree {degree}, row {row_key(case)}")
    return actual


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--sat", type=Path, required=True)
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    canonical = {}
    for line in (args.native / "root-cases.txt").read_text().splitlines():
        match = TEXT_CASE.fullmatch(line)
        if match is not None:
            degree, index, *row = map(int, match.groups())
            canonical[degree, index] = tuple(row)
    native = set()
    for path in args.native.glob("degree*-*.log"):
        for line in path.read_text().splitlines():
            match = NATIVE_DONE.fullmatch(line)
            if match is not None:
                index, degree, *row = map(int, match.groups())
                if canonical[degree, index] != tuple(row):
                    raise ValueError(f"Native row mismatch in {path}: {line}")
                native.add((degree, tuple(row)))

    log_paths = {
        (2, True): ("degree2-short-control.log", "degree2-inside-01-10.log"),
        (2, False): ("degree2-outside-00-12.log", "degree2-outside-13-32.log"),
        (3, True): ("degree3-inside.log",),
        (3, False): ("degree3-outside.log",),
    }
    incomplete = False
    for degree in (2, 3):
        expected_rows = {row for (d, _), row in canonical.items() if d == degree}
        actual_rows = set()
        for inside in (True, False):
            cases = list(second_row_cases(N, degree, inside))
            actual_rows.update(map(row_key, cases))
            anchors = [check_faces(degree, case) for case in cases]
            verdicts = {}
            for filename in log_paths[degree, inside]:
                path = args.sat / filename
                for line in path.read_text().splitlines():
                    match = SAT_CASE.fullmatch(line)
                    if match is None:
                        continue
                    row, face, state = map(int, match.groups()[:3])
                    if not 0 <= row < len(anchors) or not 0 <= face < len(anchors[row]):
                        raise ValueError(f"Face index mismatch in {path}: {line}")
                    if state != anchors[row][face]:
                        raise ValueError(f"State mismatch in {path}: {line}")
                    key = (row, face)
                    if verdicts.get(key) != "UNSAT":
                        verdicts[key] = match[4]
            covered = set()
            missing = []
            for row, states in enumerate(anchors):
                native_row = (degree, row_key(cases[row])) in native
                pending = [i for i in range(len(states)) if verdicts.get((row, i)) != "UNSAT"]
                if native_row or not pending:
                    covered.add(row)
                else:
                    missing.append((row, pending))
            print(f"degree {degree} {'inside' if inside else 'outside'}: "
                  f"{len(covered)}/{len(cases)} rows, {Counter(verdicts.values())} SAT verdicts, "
                  f"{sum(map(len, anchors))} face cases total")
            if missing:
                incomplete = True
                print(f"remaining row and face indices: {missing}")
        if actual_rows != expected_rows:
            raise ValueError(f"Native and SAT canonical rows differ at degree {degree}")
    if incomplete and args.require_complete:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
