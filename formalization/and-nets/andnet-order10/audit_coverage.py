"""Audit canonical search coverage across AND-network solver variants."""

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


def canonical_cases(degree, position, n=10):
    if degree == n - 1 and position == "outside":
        return {}
    return {
        (row, face): state
        for row, candidate in enumerate(second_row_cases(n, degree, position == "inside"))
        for face, (state, _refined) in enumerate(face_cases(degree, candidate))
    }


def audit(paths, degrees, n=10):
    keys = [(degree, position) for degree in degrees for position in ("inside", "outside")]
    expected = {key: canonical_cases(*key, n=n) for key in keys}
    verdicts = {key: {} for key in keys}

    def record(path, key, row, face, state, verdict):
        case = row, face
        if expected[key].get(case) != state:
            raise ValueError(f"{path}: wrong canonical case or state: {case}, {state}")
        if verdict not in {"SAT", "UNSAT", "UNKNOWN"}:
            raise ValueError(f"{path}: unexpected verdict for {case}: {verdict}")
        previous = verdicts[key].get(case, "UNKNOWN")
        if previous != verdict and previous != "UNKNOWN" and verdict != "UNKNOWN":
            raise ValueError(f"{path}: conflicting verdicts for {case}: {previous}, {verdict}")
        if previous == "UNKNOWN":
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
                if entry.get("event") != "case" or entry.get("n") != n:
                    continue
                key = entry["degree"], entry["position"]
                if key in expected:
                    record(path, key, entry["row"], entry["face"], entry["state"], entry["result"])
    return expected, verdicts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--n", type=int, default=10, help="dimension represented by the text logs")
    parser.add_argument("--degrees", nargs="+", type=int)
    parser.add_argument("--show-unknown", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    allowed = range(2, args.n)
    if not allowed or (args.degrees is not None and any(d not in allowed for d in args.degrees)):
        parser.error("degrees must be at least two and smaller than the dimension")
    expected, verdicts = audit(args.paths, sorted(set(args.degrees or allowed)), args.n)
    incomplete = False
    for (degree, position), cases in expected.items():
        outcomes = verdicts[degree, position]
        counts = Counter(outcomes.values())
        unsat, sat = counts["UNSAT"], counts["SAT"]
        unknown, unseen = counts["UNKNOWN"], len(cases) - len(outcomes)
        incomplete |= unsat != len(cases)
        summary = f"{unsat}/{len(cases)} refuted, {unknown} unknown, {unseen} unseen"
        if sat:
            summary += f", {sat} with a witness"
        print(f"degree {degree} {position}: {summary}")
        if args.show_unknown:
            for (row, face), state in sorted(cases.items()):
                if outcomes.get((row, face)) == "UNKNOWN":
                    print(f"  row {row} face {face} state {state}")
    if incomplete and args.require_complete:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
