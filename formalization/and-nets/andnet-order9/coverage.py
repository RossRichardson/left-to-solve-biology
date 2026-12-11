"""Merge completed canonical cases, retaining no data from a timed-out case."""
import json
from pathlib import Path
import re

base = Path(__file__).parent
declared = {}
for line in (base / "root-cases.txt").read_text().splitlines():
    m = re.fullmatch(r"degree (\d+) case (\d+) v (\d+) p (\d+) q (\d+)", line)
    if m:
        deg, idx, vertex, pos, neg = map(int, m.groups())
        declared[deg, idx] = (vertex, pos, neg)

done = {}
pattern = re.compile(
    r"completed case (\d+) degree (\d+), group representative (\d+), p=(\d+), q=(\d+), "
    r"cumulative nodes (\d+), tails (\d+)"
)
for path in sorted(base.glob("degree*-*.log")):
    # Each subprocess owns ONE canonical case so its cumulative counts are local.
    pending = None
    for line in path.read_text().splitlines():
        if line.startswith("starting case "):
            pending = None
        m = pattern.fullmatch(line)
        if m:
            idx, deg, vertex, pos, neg, nodes, tails = map(int, m.groups())
            assert declared[deg, idx] == (vertex, pos, neg)
            pending = deg, idx, nodes, tails
        # The sample wrapper emits this marker only for a zero process exit.
        positive_exit = re.fullmatch(r"case (\d+) covered; elapsed=[0-9.]+s", line)
        if positive_exit:
            assert pending is not None
            deg, idx, nodes, tails = pending
            assert idx == int(positive_exit.group(1))
            if (deg, idx) in done:
                assert done[deg, idx] == (nodes, tails)
            done[deg, idx] = (nodes, tails)
            pending = None

for degree in [2, 3]:
    ids = sorted(i for d, i in declared if d == degree)
    covered = [i for i in ids if (degree,i) in done]
    print(json.dumps({
        "degree": degree,
        "covered_cases": covered,
        "remaining_cases": [i for i in ids if i not in covered],
        "completed_nodes": sum(done[degree,i][0] for i in covered),
        "completed_tails": sum(done[degree,i][1] for i in covered),
    }))
