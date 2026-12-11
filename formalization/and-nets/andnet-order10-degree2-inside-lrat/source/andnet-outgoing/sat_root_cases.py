"""SAT instances split by the first two canonical rows of a minimum AND-net.

The all-zero state and the state with only vertex zero set select the
first two rows. Remaining relabelings within the resulting groups allow
the positive edges internal to each group to be topologically ordered.
"""

import argparse
import time
from itertools import combinations, product
from pathlib import Path

from sat_check import build, check_witness


def second_row_cases(n, degree, inside):
    inputs = tuple(range(1, degree + 1))
    others = tuple(range(degree + 1, n))
    second = (inputs if inside else others)[0]
    groups = tuple(tuple(i for i in group if i != second) for group in (inputs, others))
    for first_count, second_count, pos in product(
        range(len(groups[0]) + 1), range(len(groups[1]) + 1), (False, True)
    ):
        if inside and pos:
            # Arc second→0 is negative and arc 0→second would be positive.
            # Both can be active at zero since the other inputs in both
            # rows are all negative.
            continue
        splits = tuple((group[:count], group[count:])
                       for group, count in zip(groups, (first_count, second_count)))
        negative = set(splits[0][0] + splits[1][0])
        if not negative and not pos:
            continue
        if len(negative) + pos < degree and not pos:
            continue
        yield second, negative, pos, splits


def root_constraints(cnf, literal, n, degree, inside):
    if not 2 <= degree < n or (not inside and degree + 1 == n):
        raise ValueError("Root case has no second row")
    second = 1 if inside else degree + 1
    for j in range(1, n):
        cnf.append([-literal(0, j, 1)])
        neg = literal(0, j, 0)
        cnf.append([neg if j <= degree else -neg])
    if degree > 2:
        # If a row is all negative, fewer than degree literals would
        # contradict the chosen minimal degree of a true row at zero.
        for i in range(1, n):
            sources = [j for j in range(n) if j != i]
            positive = [literal(i, j, 1) for j in sources]
            for omitted in combinations(sources, degree - 1):
                cnf.append([*positive, *(literal(i, j, 0) for j in sources if j not in omitted)])
    cnf.append([-literal(second, 0, 0)])
    for j in range(1, n):
        if j != second:
            cnf.append([-literal(second, j, 1)])
    if not inside:
        for i in range(1, degree + 1):
            # At state 1 this row must be false.
            cnf.append([literal(i, 0, 0), *(literal(i, j, 1) for j in range(1, n) if j != i)])


def assumptions_for(n, literal, case):
    second, negative, pos, splits = case
    assumptions = [literal(second, 0, 1) * (1 if pos else -1)]
    for j in range(1, n):
        if j != second:
            assumptions.append(literal(second, j, 0) * (1 if j in negative else -1))
    for groups in splits:
        for group in groups:
            for early, late in combinations(group, 2):
                assumptions.append(-literal(early, late, 1))
    return assumptions


def instance(n, degree, inside, faces, fixed_faces, source_escape, disjoint_positive_descendants=False):
    cnf, literal, _ = build(n, True, faces, unary_duplicates=True,
                            normalize_unary=True, positive_order=False,
                            fixed_face_size=fixed_faces, source_escape=source_escape,
                            disjoint_positive_descendants=disjoint_positive_descendants)
    root_constraints(cnf, literal, n, degree, inside)
    return cnf, literal, list(second_row_cases(n, degree, inside))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=range(3, 10))
    parser.add_argument("degree", type=int)
    parser.add_argument("position", choices=("inside", "outside"))
    parser.add_argument("--faces", type=int, default=3)
    parser.add_argument("--fixed-faces", type=int, default=0)
    parser.add_argument("--source-escape", action="store_true")
    parser.add_argument("--disjoint-positive-descendants", action="store_true")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--case", type=int)
    parser.add_argument("--dimacs", type=Path)
    args = parser.parse_args()
    if args.dimacs is not None and args.case is None:
        parser.error("--dimacs requires --case")

    start = time.monotonic()
    inside = args.position == "inside"
    cnf, literal, cases = instance(args.n, args.degree, inside, args.faces,
                                   args.fixed_faces, args.source_escape,
                                   args.disjoint_positive_descendants)
    if args.case is not None and args.case not in range(len(cases)):
        parser.error(f"--case must identify one of {len(cases)} cases (starting at 0)")

    selected = range(len(cases)) if args.case is None else (args.case,)
    if args.dimacs is not None:
        cnf.to_file(args.dimacs, assumptions_for(args.n, literal, cases[args.case]))
        return

    from pysat.solvers import Solver

    with Solver(name=args.solver, bootstrap_with=cnf.clauses) as solver:
        for index in selected:
            case = cases[index]
            print(f"case {index}/{len(cases)}: row {case[0]}, "
                  f"negative {sorted(case[1])}, positive 0={case[2]}", flush=True)
            if solver.solve(assumptions=assumptions_for(args.n, literal, case)):
                check_witness(solver.get_model(), literal, args.n)
                raise RuntimeError("Verified SAT witness")
            print(f"UNSAT after {time.monotonic() - start:.2f}s, "
                  f"{solver.accum_stats()['conflicts']} conflicts", flush=True)


if __name__ == "__main__":
    main()
