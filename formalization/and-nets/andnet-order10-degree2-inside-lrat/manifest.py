"""Verify archived run outputs and total coverage of the requested canonical rows."""
import argparse
import csv
import hashlib
import json
from pathlib import Path


BASE = Path(__file__).resolve().parent
LOGS = BASE / "logs"
FACES = {5: 7, 6: 7, 7: 12, 8: 15, 9: 16, 10: 15, 11: 12, 12: 7}
FIELDS = ("first", "last", "cases", "variables", "clauses", "cnf_sha256", "cnf_bytes",
          "lrat_sha256", "lrat_bytes", "stdout_sha256", "generation_s", "check_s", "limit_s")


def main(names):
    covered = set()
    records = []
    for name in names:
        row = json.loads((LOGS / (name + ".json")).read_text())
        checked = (LOGS / (name + ".verify.log")).read_bytes()
        assert row["status"] == "VERIFIED UNSAT" and row["check_exit"] == 0
        assert row["lrat"]["solver_exit"] == 20 and row["lrat"]["bytes"] > 0
        assert hashlib.sha256(checked).hexdigest() == row["stdout_sha256"]
        assert b"s VERIFIED UNSAT" in checked and row["cnf_sha256"].encode() in checked
        indices = set(range(row["first"], row["last"] + 1))
        assert covered.isdisjoint(indices) and indices <= FACES.keys()
        assert row["cases"] == sum(FACES[i] for i in indices)
        covered.update(indices)
        records.append({**row, "lrat_sha256": row["lrat"]["sha256"], "lrat_bytes": row["lrat"]["bytes"]})
    assert covered == FACES.keys()
    with (BASE / "certificate-sha256.tsv").open("w") as out:
        writer = csv.DictWriter(out, fieldnames=FIELDS, delimiter="\t", lineterminator="\n",
                                extrasaction="ignore")
        writer.writeheader()
        writer.writerows(sorted(records, key=lambda r: r["first"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="+")
    main(parser.parse_args().groups)
