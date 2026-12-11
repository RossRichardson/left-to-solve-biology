"""Audit the canonical order-ten search coverage across solver variants."""

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "andnet-outgoing"))
from sat_face_cases import face_cases
from sat_root_cases import second_row_cases


LOG_NAME = re.compile(r"degree(\d+)-(inside|outside)(?:-[\w-]+)?\.log")
VERDICT = re.compile(r"row (\d+) face (\d+) state (\d+): (UNSAT|UNKNOWN), .*")


def canonical_cases(degree, position):
    if degree == 9 and position == "outside":
        return {}
    return {
        (row, face): state
        for row, candidate in enumerate(second_row_cases(10, degree, position == "inside"))
        for face, (state, _refined) in enumerate(face_cases(degree, candidate))
    }


def audit(paths, degrees):
    keys = [(degree, position) for degree in degrees for position in ("inside", "outside")]
    expected = {key: canonical_cases(*key) for key in keys}
    verdicts = {key: {} for key in keys}

    def record(path, key, row, face, state, verdict):
        case = row, face
        if expected[key].get(case) != state:
            raise ValueError(f"{path}: wrong canonical case or state: {case}, {state}")
        if verdicts[key].get(case) != "UNSAT":
            verdicts[key][case] = verdict

    for root in paths:
        for path in sorted(root.glob("*.log")):
            match = LOG_NAME.fullmatch(path.name)
            if match is None:
                continue
            key = int(match[1]), match[2]
            if key not in expected:
                continue
            for line in path.read_text().splitlines():
                match = VERDICT.fullmatch(line)
                if match is None:
                    continue
                row, face, state = map(int, match.groups()[:3])
                record(path, key, row, face, state, match[4])
        for path in sorted(root.glob("*.jsonl")):
            for line in path.read_text().splitlines():
                if not line.strip():
                    continue
                entry = json.loads(line)
                if entry.get("event") != "case" or entry.get("n") != 10:
                    continue
                key = entry["degree"], entry["position"]
                if key in expected:
                    record(path, key, entry["row"], entry["face"], entry["state"], entry["result"])
    return expected, verdicts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--degrees", nargs="+", type=int, choices=range(2, 10),
                        default=range(2, 10))
    parser.add_argument("--show-unknown", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    expected, verdicts = audit(args.paths, sorted(set(args.degrees)))
    incomplete = False
    for (degree, position), cases in expected.items():
        outcomes = verdicts[degree, position]
        counts = Counter(outcomes.values())
        unsat, unknown, unseen = counts["UNSAT"], counts["UNKNOWN"], len(cases) - len(outcomes)
        incomplete |= unsat != len(cases)
        print(f"degree {degree} {position}: {unsat}/{len(cases)} refuted, "
              f"{unknown} unknown, {unseen} unseen")
        if args.show_unknown:
            for (row, face), state in sorted(cases.items()):
                if outcomes.get((row, face)) == "UNKNOWN":
                    print(f"  row {row} face {face} state {state}")
    if incomplete and args.require_complete:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
