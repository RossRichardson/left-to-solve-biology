"""Exclude local negative cycles directly in the space of signed AND rows.

A signed cycle is active somewhere exactly when its row literals, after
omitting each cycle input, have no conflicting requirement. The local
state bits can therefore be eliminated from each cycle constraint.
"""

import argparse
import time
from itertools import permutations

from pysat.solvers import Solver

from sat_check import build, check_witness


def signed_cycles(adjacency, min_length, max_length):
    """Yield simple odd-parity cycles with the smallest vertex first."""
    n = len(adjacency)

    def visit(start, end, seen, path, parity, low, high):
        for target, sign, required_low, required_high in adjacency[end]:
            if target < start:
                continue
            next_low = low | required_low
            next_high = high | required_high
            if next_low & next_high:
                continue
            next_parity = parity ^ (sign == 0)
            edge = (target, end, sign)
            if target == start:
                if next_parity and len(path) + 1 >= min_length:
                    yield (*path, edge)
            elif len(path) + 1 < max_length and target not in seen:
                yield from visit(start, target, seen | {target}, (*path, edge),
                                 next_parity, next_low, next_high)

    for start in range(n):
        yield from visit(start, start, {start}, (), False, 0, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=range(2, 12))
    parser.add_argument("--eager", type=int, default=3)
    parser.add_argument("--batch", type=int, default=40)
    parser.add_argument("--faces", type=int, default=3)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--unary-duplicates", action="store_true")
    parser.add_argument("--normalize-unary", action="store_true")
    args = parser.parse_args()
    n = args.n
    begin = time.monotonic()
    cnf, literal, variables = build(n, True, args.faces, args.unary_duplicates, local=False,
                                    normalize_unary=args.normalize_unary)
    allowed = [[] for _ in range(n)]
    for j, i in permutations(range(n), 2):
        for sign in range(1 + (j < i)):
            allowed[j].append((i, sign, 0, 0))

    conflicts = {}
    cycles = set()

    def add_cycle(cycle, append):
        if cycle in cycles:
            return
        cycles.add(cycle)
        clause = [-literal(*edge) for edge in cycle]
        for source in range(n):
            targets = [target for target, predecessor, _ in cycle
                       if source != target and source != predecessor]
            for i, j in permutations(targets, 2):
                if source > j:
                    continue
                key = (i, j, source)
                flag = conflicts.get(key)
                if flag is None:
                    flag = variables.id(("opposed", *key))
                    low, high = literal(i, source, 0), literal(j, source, 1)
                    append([-flag, low])
                    append([-flag, high])
                    append([flag, -low, -high])
                    conflicts[key] = flag
                clause.append(flag)
        append(clause)

    for cycle in signed_cycles(allowed, 2, args.eager):
        add_cycle(cycle, cnf.append)
    print(f"n={n}: {cnf.nv} variables, {len(cnf.clauses)} clauses, {len(cycles)} cycles",
          flush=True)

    # Kissat has no incremental API. Keep the modest CNF in memory if used.
    incremental = not args.solver.startswith(("ks", "kissat"))
    solver = Solver(name=args.solver, bootstrap_with=cnf.clauses)
    try:
        attempt = 0
        while solver.solve():
            attempt += 1
            chosen = set(solver.get_model())
            selected = [[(j, b) for j in range(n) for b in (0, 1)
                         if literal(i, j, b) in chosen] for i in range(n)]
            adjacency = [[] for _ in range(n)]
            for i, row in enumerate(selected):
                low = sum(1 << j for j, b in row if not b)
                high = sum(1 << j for j, b in row if b)
                for j, b in row:
                    adjacency[j].append((i, b, low & ~(1 << j), high & ~(1 << j)))
            additions = 0
            append = solver.add_clause if incremental else cnf.append
            for cycle in signed_cycles(adjacency, 2, n):
                if cycle in cycles:
                    raise RuntimeError("solver model violates an existing cycle constraint")
                add_cycle(cycle, append)
                additions += 1
                if additions >= args.batch:
                    break
            if not additions:
                check_witness(solver.get_model(), literal, n)
                print(f"n={n}: SAT after {attempt} models", flush=True)
                return
            if attempt % 500 == 0:
                print(f"n={n}: {attempt} models, {len(cycles)} cycles, "
                      f"{time.monotonic() - begin:.2f}s", flush=True)
            if not incremental:
                solver.delete()
                solver = Solver(name=args.solver, bootstrap_with=cnf.clauses)
        print(f"n={n}: UNSAT after {attempt} models, {len(cycles)} cycles, "
              f"{time.monotonic() - begin:.2f}s", flush=True)
        print(solver.accum_stats(), flush=True)
    finally:
        solver.delete()


if __name__ == "__main__":
    main()
