"""Join dimension-ten degree-two outside LRAT receipts to exact canonical cubes."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
NETS = HERE.parent.parent
sys.path.insert(0, str(NETS / "andnet-outgoing"))
from sat_face_cases import face_cases
from sat_root_cases import second_row_cases

VERIFIED = re.compile(r"(\S+\.cnf): s VERIFIED UNSAT, [0-9.]+s, cnf sha256 ([0-9a-f]{64})")
BOUNDS = re.compile(r"-r(\d+)(?:-(\d+))?(?:-f(\d+)(?:-(\d+))?)?(?:-|$)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def certificate_inputs(local, published):
    jobs = {}
    for path in sorted(local.glob("*.gen.*")):
        if path.suffix in (".log", ".jsonl"):
            name = path.name.split(".gen.")[0]
            require(name not in jobs, f"Duplicate generator for {name}")
            jobs[name] = path, local / (name + ".verify.log")
    for path in local.glob("*.verify.log"):
        require(path.name.removesuffix(".verify.log") in jobs, f"Missing generator for {path}")
    older = {"degree2-outside-r14-f1-eager5": "outside-d2-eager-r14f1.jsonl",
             "degree2-outside-r14-f2-10-refined": "degree2-outside-r14-f2-10-refined.jsonl"}
    for name, gen in older.items():
        pair = published / gen, published / (name + "-cake.log")
        require(all(p.is_file() for p in pair), f"Missing published evidence for {name}")
        jobs[name] = pair
    return jobs


def check_receipt(name, gen, match, cases):
    records = [json.loads(line) for line in gen.read_text().splitlines() if line.strip()]
    starts = [r for r in records if r["event"] == "start"]
    exports = [r for r in records if r["event"] == "dimacs"]
    require(len(starts) == len(exports) == 1, f"{name}: ambiguous generator record")
    start, export = starts[0], exports[0]
    args = start["args"]
    require((args["n"], args["degree"], args["position"]) == (10, 2, "outside"),
            f"{name}: incorrect problem")
    if "row" in args:
        first = last = args["row"]
        low = high = args["face"]
    else:
        first = args["row_start"]
        last = 38 if args["row_end"] is None else args["row_end"]
        low, high = args["face_start"], args["face_end"]
        require(start["rows_total"] == 39, f"{name}: wrong row total")
    require(0 <= first <= last < 39 and 0 <= low and (high is None or low <= high),
            f"{name}: invalid ranges")
    selected = {key for key in cases if first <= key[0] <= last and low <= key[1]
                and (high is None or key[1] <= high)}
    bounds = BOUNDS.search(name)
    require(bounds is not None, f"{name}: missing filename range")
    r0, r1, f0, f1 = bounds.groups()
    named = {k for k in cases if int(r0) <= k[0] <= int(r1 or r0)
             and (f0 is None or int(f0) <= k[1] <= int(f1 or f0))}
    require(selected and named == selected, f"{name}: filename and generation ranges disagree")
    require(len(selected) == start.get("selected", start.get("expected")), f"{name}: wrong count")
    emitted = [r for r in records if r["event"] == "case"]
    if "cases" in export:
        require(export["cases"] == len(selected), f"{name}: DIMACS count mismatch")
    else:
        require(len(selected) == len(emitted) == 1 and "row" in args,
                f"{name}: missing DIMACS count for a batch")
    if emitted or args.get("dimacs_on_success") or args.get("dimacs_on_unsat"):
        keys = []
        for r in emitted:
            require((r["n"], r["degree"], r["position"], r["result"]) == (10, 2, "outside", "UNSAT"),
                    f"{name}: unexpected solver case")
            keys.append((r["row"], r["face"], r["state"]))
        require(len(keys) == len(selected) and set(keys) == selected, f"{name}: wrong emitted tuples")
        ends = [r for r in records if r["event"] == "end"]
        require(len(ends) == 1 and ends[0]["expected"] == len(selected)
                and ends[0]["results"] == {"UNSAT": len(selected)}, f"{name}: wrong final count")
    filename, digest = match.groups()
    exported = export.get("path") or export["dimacs"]
    require(Path(exported).name == filename == name + ".cnf" and export["sha256"] == digest,
            f"{name}: checked formula differs from exported CNF")
    return selected, digest


def main():
    published = NETS / "andnet-order10/sat-logs"
    if not published.is_dir():
        published = NETS / "research-checkout/formalization/and-nets/andnet-order10/sat-logs"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path, default=HERE)
    parser.add_argument("--published", type=Path, default=published)
    parser.add_argument("--ledger", type=Path, help="write receipt hashes and one record per canonical cube")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    cases = {(i, j, state) for i, row in enumerate(second_row_cases(10, 2, False))
             for j, (state, _) in enumerate(face_cases(2, row))}
    require(len(cases) == 457 and len({k[0] for k in cases}) == 39, "Wrong canonical universe")
    coverage = defaultdict(list)
    receipts, skipped = [], []
    for name, (gen, receipt) in sorted(certificate_inputs(args.local, args.published).items()):
        log = receipt.read_text().strip() if receipt.exists() else ""
        match = VERIFIED.fullmatch(log)
        if match is None:
            require("VERIFIED UNSAT" not in log, f"{receipt}: malformed success")
            skipped.append((name, "no checker verdict" if not log else "checker did not verify"))
            continue
        selection, digest = check_receipt(name, gen, match, cases)
        receipts.append((name, digest, len(selection)))
        for key in selection:
            coverage[key].append(name)
    missing = sorted(cases - coverage.keys())
    repeats = sum(len(hits)-1 for hits in coverage.values())
    multiple = sum(len(hits) > 1 for hits in coverage.values())
    summary = (f"{len(coverage)}/457 distinct cubes verified; {len(missing)} missing; "
               f"{len(receipts)} successful receipts; {multiple} cubes covered more than once "
               f"({repeats} extra receipt memberships).")
    print(summary)
    remaining = Counter(k[0] for k in missing)
    print("Remaining by row:", dict(sorted(remaining.items())))
    if args.ledger:
        lines = ["# " + summary]
        lines += [f"# receipt\t{name}\t{digest}\t{count}" for name, digest, count in receipts]
        lines += [f"# excluded\t{name}\t{reason}" for name, reason in skipped]
        lines.append("row\tface\tanchor_state\tverified_receipts")
        for r, f, s in sorted(cases):
            lines.append(f"{r}\t{f}\t{s}\t" + (",".join(coverage.get((r, f, s), [])) or "MISSING"))
        args.ledger.write_text("\n".join(lines) + "\n")
    if args.require_complete and missing:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
