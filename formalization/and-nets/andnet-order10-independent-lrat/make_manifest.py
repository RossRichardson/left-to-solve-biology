"""Collect checked formula and proof fingerprints and validate degree coverage."""
import argparse
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
LOGS = BASE / "logs"
EXPECTED = {4: (100, 255), 5: (50, 146), 6: (20, 69), 7: (6, 22),
            8: (1, 1), 9: (0, 0)}
COLUMNS = ("group", "cases", "variables", "clauses", "cnf_bytes", "cnf_sha256",
           "lrat_bytes", "lrat_sha256", "generation_s", "check_s", "total_s",
           "solver_time_limit_s", "stdout_sha256")


def checked_record(path):
    record = json.loads(path.read_text())
    if record["status"] != "VERIFIED UNSAT":
        return None
    assert record["check_exit"] == 0 and record["lrat"]["solver_exit"] == 20
    log = path.with_name(path.stem + ".verify.log").read_bytes()
    assert b"s VERIFIED UNSAT" in log
    assert record["cnf_sha256"].encode() in log
    assert hashlib.sha256(log).hexdigest() == record["stdout_sha256"]
    return record


def main(minimum_degree, partial):
    rows = [COLUMNS]
    for degree, counts in EXPECTED.items():
        if degree < minimum_degree:
            continue
        for pos, expected in zip(("inside", "outside"), counts):
            if degree == 9 and pos == "outside":
                continue
            stem = f"d{degree}-{pos}"
            candidates = sorted(LOGS.glob(stem + "*.json"))
            records = [record for p in candidates if (record := checked_record(p))]
            full = [row for row in records if row["root_range"] is None]
            if full:
                assert len(full) == 1
                records = full
            elif records:
                records.sort(key=lambda row: row["root_range"])
                from source import sat_root_cases
                group_count = len(list(sat_root_cases.second_row_cases(10, degree, pos == "inside")))
                indices = [i for row in records for i in range(row["root_range"][0], row["root_range"][1] + 1)]
                assert indices == sorted(set(indices)) and all(0 <= i < group_count for i in indices)
                if not partial:
                    assert indices == list(range(group_count)), (stem, indices)
            case_total = sum(row["cases"] for row in records)
            assert case_total <= expected
            if not partial:
                assert records and case_total == expected, (stem, expected)
            for row in records:
                suffix = "" if row["root_range"] is None else "-r{}-{}".format(*row["root_range"])
                result = {**row, "group": stem + suffix, "lrat_bytes": row["lrat"]["bytes"],
                          "lrat_sha256": row["lrat"]["sha256"]}
                rows.append(tuple(str(result[k]) for k in COLUMNS))
    filename = "partial-certificate-sha256.tsv" if partial else "certificate-sha256.tsv"
    (BASE / filename).write_text("\n".join("\t".join(row) for row in rows) + "\n")


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(BASE / "source"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimum-degree", type=int, choices=(4, 5), default=4)
    parser.add_argument("--partial", action="store_true")
    options = parser.parse_args()
    main(options.minimum_degree, options.partial)
