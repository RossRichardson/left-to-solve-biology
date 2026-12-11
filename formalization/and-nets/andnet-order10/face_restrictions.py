"""Search known order-twelve Boolean witnesses for a smaller coordinate restriction."""

import argparse
import ast
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_and_net import cycle_is_local, negative_static_cycles, rules as attractive_rules


def ruet_rules():
    rows = [{} for _ in range(12)]
    for i in range(4):
        first, second = 4 + 2 * i, 5 + 2 * i
        rows[first] = {i: 1, second: 1}
        rows[second] = {i: 1}
        rows[(i + 1) % 4][first] = 0
        rows[(i + 2) % 4].update({i: 0, second: 0})
    return rows


def values(rows):
    masks = [
        None if row is None else (
            sum(1 << j for j, bit in row.items() if bit),
            sum(1 << j for j, bit in row.items() if not bit),
        )
        for row in rows
    ]
    return [
        sum(1 << i for i, pair in enumerate(masks)
            if pair is not None and x & pair[0] == pair[0] and not x & pair[1])
        for x in range(1 << len(rows))
    ]


def uncovered_faces(images, n):
    """A state witnesses each face clamping at least its disagreement set."""
    weight = [0] * (1 << n)
    for state in range(1, 1 << n):
        bit = state & -state
        weight[state] = weight[state ^ bit] + 3 ** (bit.bit_length() - 1)
    seen = bytearray(3 ** n)
    full = (1 << n) - 1
    for x, image in enumerate(images):
        wrong = x ^ image
        free = full ^ wrong
        extra = free
        while True:
            clamped = extra | wrong
            seen[weight[clamped] + weight[x & clamped]] = 1
            if not extra:
                break
            extra = (extra - 1) & free
    missing = seen.count(0) - (not seen[0])
    if not missing:
        return 0, {}
    first = seen.index(0, 1)
    clamped = {}
    for i in range(n):
        first, digit = divmod(first, 3)
        if digit:
            clamped[i] = digit - 1
    return missing, clamped


def restrict(rows, fixed):
    kept = [i for i in range(len(rows)) if i not in fixed]
    names = {i: k for k, i in enumerate(kept)}
    result = []
    for i in kept:
        row = rows[i]
        if row is None or any(j in fixed and fixed[j] != bit for j, bit in row.items()):
            result.append(None)
        else:
            result.append({names[j]: bit for j, bit in row.items() if j in names})
    return result


def remove_constants(rows):
    while True:
        fixed = {i: int(rows[i] is not None) for i in range(len(rows)) if not rows[i]}
        if not fixed:
            return rows
        rows = restrict(rows, fixed)


def validate(rows, images):
    n = len(rows)
    for x, image in enumerate(images):
        if x == image:
            raise ValueError(f"Fixed point at state {x}")
        edges = [[] for _ in rows]
        for j in range(n):
            changed = image ^ images[x ^ (1 << j)]
            while changed:
                bit = changed & -changed
                changed ^= bit
                i = bit.bit_length() - 1
                negative = (x >> j ^ image >> i) & 1
                edges[j].append((i, negative))
        for i in range(n):
            seen = {(i, 0)}
            pending = [(i, 0)]
            while pending:
                vertex, parity = pending.pop()
                for neighbor, flip in edges[vertex]:
                    end = neighbor, parity ^ flip
                    if end == (i, 1):
                        raise ValueError(f"Negative local cycle at state {x}, vertex {i}")
                    if end not in seen:
                        seen.add(end)
                        pending.append(end)


def log_controls(path):
    for line in path.read_text().splitlines():
        start = line.find("[{")
        if start < 0:
            continue
        end = line.index("]", start)
        rows = ast.literal_eval(line[start:end + 1])
        if len(rows) == 12:
            yield rows


def merge(rows, removed, retained, relation):
    """Substitute x_removed = x_retained XOR relation, then omit that row."""
    kept = [i for i in range(len(rows)) if i != removed]
    names = {old: new for new, old in enumerate(kept)}
    result = []
    for i in kept:
        merged = {}
        for source, bit in rows[i].items():
            target = names[retained if source == removed else source]
            bit ^= relation if source == removed else 0
            if target in merged and merged[target] != bit:
                merged = None
                break
            merged[target] = bit
        result.append(merged)
    return remove_constants(result)


def scan_merges(rows):
    outcomes = Counter()
    seen = set()
    for removed in range(len(rows)):
        for retained in range(len(rows)):
            if removed == retained:
                continue
            for relation in (0, 1):
                smaller = merge(rows, removed, retained, relation)
                key = tuple(tuple(sorted(row.items())) for row in smaller)
                if key in seen:
                    outcomes["repeated"] += 1
                    continue
                seen.add(key)
                images = values(smaller)
                if any(x == image for x, image in enumerate(images)):
                    outcomes["fixed_point"] += 1
                elif any(cycle_is_local(smaller, cycle) for cycle in negative_static_cycles(smaller)):
                    outcomes["negative_cycle"] += 1
                else:
                    validate(smaller, images)
                    return outcomes, (removed, retained, relation, smaller)
    return outcomes, None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("logs", nargs="*", type=Path)
    parser.add_argument("--merges", action="store_true")
    args = parser.parse_args()
    controls = [ruet_rules(), attractive_rules()]
    for log in args.logs:
        controls.extend(log_controls(log))
    for index, rows in enumerate(controls):
        images = values(rows)
        validate(rows, images)
        missing, fixed = uncovered_faces(images, len(rows))
        result = {"control": index, "missing_proper_faces": missing}
        if missing:
            smaller = remove_constants(restrict(rows, fixed))
            validate(smaller, values(smaller))
            result.update(clamping=fixed, dimension=len(smaller), witness=smaller)
            print(json.dumps(result), flush=True)
            return
        if args.merges:
            outcomes, found = scan_merges(rows)
            result["merges"] = outcomes
            if found is not None:
                removed, retained, relation, smaller = found
                result.update(merge=(removed, retained, relation), dimension=len(smaller), witness=smaller)
                print(json.dumps(result), flush=True)
                return
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
