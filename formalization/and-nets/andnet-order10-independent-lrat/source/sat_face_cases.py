"""Split a normalized AND-network search by a clamped fixed-point witness."""

import argparse
import time
from itertools import combinations, permutations, product
from pathlib import Path

from sat_check import build, check_witness
from sat_root_cases import assumptions_for, root_constraints, second_row_cases


def add_negative_closure(cnf, variables, literal, n):
    """The positive DAG can be expanded out of the fixed-point equations."""
    vertices = range(n)

    def reach(source, target):
        return variables.id(("global order", source, target))

    def prevents(source, target):
        return variables.id(("expanded negative", source, target))

    def conjunction(a, b, key):
        both = variables.id(key)
        cnf.extend(([-both, a], [-both, b], [both, -a, -b]))
        return both

    # The base formula requires reach to include positive edges and to
    # be acyclic and transitive. The predecessor witnesses make it exact.
    for source in vertices:
        for target in vertices:
            if source == target:
                continue
            incoming = [literal(target, source, 1)]
            for predecessor in vertices:
                if predecessor != source and predecessor != target:
                    incoming.append(conjunction(
                        reach(source, predecessor), literal(target, predecessor, 1),
                        ("reach predecessor", source, predecessor, target),
                    ))
            cnf.append([-reach(source, target), *incoming])

    # The expanded inhibitory inputs of a row are the union of the
    # inhibitors of all its positive ancestors, including the row itself.
    for source in vertices:
        for target in vertices:
            inputs = [literal(target, source, 0)]
            for ancestor in vertices:
                if ancestor != target and ancestor != source:
                    inputs.append(conjunction(
                        literal(ancestor, source, 0), reach(ancestor, target),
                        ("expanded negative witness", source, ancestor, target),
                    ))
            edge = prevents(source, target)
            cnf.append([-edge, *inputs])
            cnf.extend([-term, edge] for term in inputs)

    # The two maps have exactly the same fixed points. Require the absence
    # of an all-negative fixed point as another propagation constraint.
    for state in range(1 << n):
        active = [j for j in vertices if state >> j & 1]
        differences = []
        for i in vertices:
            incoming = [prevents(j, i) for j in active]
            if state >> i & 1:
                differences.extend(incoming)
            else:
                miss = variables.id(("expanded difference", state, i))
                cnf.extend([-miss, -term] for term in incoming)
                differences.append(miss)
        cnf.append(differences)


def add_short_cycles(cnf, variables, literal, n, max_length):
    """Explicit clauses input the local obstruction to each short signed cycle."""
    for size in range(3, max_length + 1):
        for start, *others in combinations(range(n), size):
            for rest in permutations(others):
                order = (start, *rest, start)
                edges = tuple(zip(order, order[1:]))
                blockers = []
                for source in range(n):
                    affected = [target for predecessor, target in edges
                                if source not in (predecessor, target)]
                    for low, high in permutations(affected, 2):
                        key = ("cycle clash", source, low, high)
                        if key not in variables.variables:
                            clash = variables.id(key)
                            zero, one = literal(low, source, 0), literal(high, source, 1)
                            cnf.extend(([-clash, zero], [-clash, one], [clash, -zero, -one]))
                        blockers.append(variables.id(key))

                # The descendant-cone cut already forbids a closed walk
                # with exactly one negative arc; use the remaining odd counts.
                for negatives in range(3, size + 1, 2):
                    for negative_edges in combinations(edges, negatives):
                        negative_edges = set(negative_edges)
                        cnf.append([
                            *(-literal(target, source, int((source, target) not in negative_edges))
                              for source, target in edges),
                            *blockers,
                        ])


def face_cases(degree, case):
    """Canonical states fixing every row except row zero, with the root set to zero."""
    second, negative, pos, splits = case
    inside, outside = splits
    for counts in product(*(range(len(group) + 1) for group in outside)):
        ones = {i for group, count in zip(outside, counts) for i in group[:count]}
        for second_bit in range(1 + (second > degree)):
            state_ones = ones | ({second} if second_bit else set())
            # At this state x_0=0. Check its compatibility with the known
            # second row before constructing the SAT assumptions.
            if second_bit != (not pos and negative.isdisjoint(state_ones)):
                continue
            state = sum(1 << i for i in state_ones)
            if state == 0:
                # The positive DAG has at least two sources: if it had a
                # unique source it would reach each of its negative parents.
                # Both source rows are true at zero.
                continue
            outside_refined = tuple(part for group, count in zip(outside, counts)
                                    for part in (group[:count], group[count:]))
            yield state, (second, negative, pos, (inside, outside_refined))


def canonical_cubes(n, degree, cases, indices, literal, variables,
                    baseline=False, selected_face=None):
    for index in indices:
        case = cases[index]
        anchors = [(None, case)] if baseline else list(face_cases(degree, case))
        if selected_face is not None and selected_face not in range(len(anchors)):
            raise ValueError(f"--face-case must identify one of {len(anchors)} cases (starting at 0)")
        for face_index, (state, refined) in enumerate(anchors):
            if selected_face is not None and face_index != selected_face:
                continue
            assumptions = assumptions_for(n, literal, refined)
            if state is not None:
                for i in range(1, n):
                    output = variables.id(("output", i, state))
                    assumptions.append(output if state >> i & 1 else -output)
            yield index, face_index, state, assumptions


def add_anchor_order(cnf, variables, literal, n, cubes):
    """A nonempty zero-face fixed point activates a down-set of positive arcs."""
    sources = []
    for i in range(n):
        source = variables.id(("positive source", i))
        incoming = [literal(i, j, 1) for j in range(n) if j != i]
        cnf.append([source, *incoming])
        cnf.extend([-source, -edge] for edge in incoming)
        sources.append(source)
    for state in sorted({state for _, _, state, _ in cubes if state is not None}):
        active = [i for i in range(n) if state >> i & 1]
        inactive = [i for i in range(n) if not state >> i & 1]
        flag = variables.id(("face active set", state))
        cnf.append([-flag, *(sources[i] for i in active)])
        cnf.extend([-flag, -variables.id(("global order", a, b))]
                   for a in inactive for b in active)
    for _, _, state, assumptions in cubes:
        if state is not None:
            assumptions.append(variables.id(("face active set", state)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(4, 11))
    parser.add_argument("degree", type=int)
    parser.add_argument("position", choices=("inside", "outside"))
    roots = parser.add_mutually_exclusive_group()
    roots.add_argument("--root-case", type=int)
    roots.add_argument("--root-range", type=int, nargs=2, metavar=("FIRST", "LAST"))
    parser.add_argument("--face-case", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--negative-closure", action="store_true")
    parser.add_argument("--short-cycles", type=int, choices=range(3, 6))
    parser.add_argument("--fixed-faces", default=2, type=int, choices=range(0, 4))
    parser.add_argument("--anchor-order", action="store_true")
    parser.add_argument("--dimacs", type=Path)
    args = parser.parse_args()
    if args.face_case is not None and (args.root_case is None or args.baseline):
        parser.error("--face-case needs --root-case and an anchored run")

    start = time.monotonic()
    inside = args.position == "inside"
    cnf, literal, variables = build(
        args.n, True, 3, unary_duplicates=True, normalize_unary=True,
        positive_order=False, fixed_face_size=args.fixed_faces, disjoint_positive_descendants=True,
    )
    root_constraints(cnf, literal, args.n, args.degree, inside)
    if args.negative_closure:
        add_negative_closure(cnf, variables, literal, args.n)
    if args.short_cycles:
        add_short_cycles(cnf, variables, literal, args.n, args.short_cycles)
    cases = list(second_row_cases(args.n, args.degree, inside))
    if args.root_case is not None and args.root_case not in range(len(cases)):
        parser.error(f"--root-case must identify one of {len(cases)} cases (starting at 0)")
    if args.root_range is not None:
        first, last = args.root_range
        if not 0 <= first <= last < len(cases):
            parser.error(f"--root-range must identify a range within 0..{len(cases) - 1}")
        indices = range(first, last + 1)
    else:
        indices = range(len(cases)) if args.root_case is None else [args.root_case]
    try:
        cubes = list(canonical_cubes(args.n, args.degree, cases, indices, literal, variables,
                                     args.baseline, args.face_case))
    except ValueError as error:
        parser.error(str(error))
    if args.anchor_order:
        add_anchor_order(cnf, variables, literal, args.n, cubes)
    if args.dimacs is not None:
        selectors = []
        for index, face_index, _state, assumptions in cubes:
            selector = variables.id(("canonical cube", index, face_index))
            selectors.append(selector)
            cnf.extend([-selector, lit] for lit in assumptions)
        cnf.append(selectors)
        cnf.to_file(args.dimacs)
        print(f"{len(cubes)} cases in {args.dimacs}, {cnf.nv} variables, {len(cnf.clauses)} clauses")
        return

    from pysat.solvers import Solver

    proved = unresolved = 0
    sizes = {index: 0 for index in indices}
    for index, _, _, _ in cubes:
        sizes[index] += 1
    previous = None
    with Solver(name=args.solver, bootstrap_with=cnf.clauses) as solver:
        for index, face_index, state, assumptions in cubes:
            if index != previous:
                print(f"row case {index}/{len(cases)}: {sizes[index]} compatible face cases",
                      flush=True)
                previous = index
            if args.budget is None:
                result = solver.solve(assumptions=assumptions)
            else:
                solver.conf_budget(args.budget)
                result = solver.solve_limited(assumptions=assumptions)
            if result is True:
                check_witness(solver.get_model(), literal, args.n)
                raise RuntimeError("Verified SAT witness")
            verdict = "UNSAT" if result is False else "UNKNOWN"
            proved += result is False
            unresolved += result is None
            print(f"row {index} face {face_index} state {state}: {verdict}, "
                  f"{solver.accum_stats()['conflicts']} cumulative conflicts, "
                  f"{time.monotonic() - start:.2f}s", flush=True)
    print(f"{proved} cases refuted, {unresolved} unresolved, {time.monotonic() - start:.2f}s",
          flush=True)
    if unresolved:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
