"""Split a normalized AND-network search by a clamped fixed-point witness."""

import argparse
import time
from itertools import combinations, permutations, product
from pathlib import Path

from sat_check import build, check_witness, output_literal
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
                    baseline=False, selected_face=None, height_order=None, fold_self=False):
    for index in indices:
        case = cases[index]
        anchors = [(None, case)] if baseline else list(face_cases(degree, case))
        if selected_face is not None and selected_face not in range(len(anchors)):
            raise ValueError(f"--face-case must identify one of {len(anchors)} cases (starting at 0)")
        for face_index, (state, refined) in enumerate(anchors):
            if selected_face is not None and face_index != selected_face:
                continue
            assumptions = assumptions_for(n, literal, refined)
            if height_order is not None:
                for groups in refined[3]:
                    for group in groups:
                        assumptions.extend(height_order[early, late]
                                           for early, late in zip(group, group[1:]))
            if state is not None:
                for i in range(1, n):
                    output = output_literal(variables, i, state, fold_self)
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


def add_height_order(cnf, variables, literal, n):
    """Order equal-status vertices by longest positive path ending there."""
    vertices = range(n)
    height = {(i, depth): variables.id(("positive height", i, depth))
              for i in vertices for depth in range(1, n)}
    for i in vertices:
        for depth in range(1, n):
            witnesses = []
            for j in vertices:
                if i == j:
                    continue
                arc = literal(i, j, 1)
                if depth == 1:
                    witnesses.append(arc)
                    continue
                flag = variables.id(("positive height witness", j, i, depth))
                parent = height[j, depth - 1]
                cnf.extend(([-flag, arc], [-flag, parent], [flag, -arc, -parent]))
                witnesses.append(flag)
            level = height[i, depth]
            cnf.append([-level, *witnesses])
            cnf.extend([-witness, level] for witness in witnesses)

    for ancestor, descendant in permutations(vertices, 2):
        reach = variables.id(("global order", ancestor, descendant))
        cnf.append([-reach, height[descendant, 1]])
        for depth in range(1, n - 1):
            cnf.append([-reach, -height[ancestor, depth], height[descendant, depth + 1]])
        cnf.append([-reach, -height[ancestor, n - 1]])

    ordered = {}
    for early, late in combinations(vertices, 2):
        flag = variables.id(("ordered positive height", early, late))
        ordered[early, late] = flag
        cnf.extend([-flag, -height[early, depth], height[late, depth]]
                   for depth in range(1, n))
    return ordered


def add_singleton_scc(cnf, variables, n, fold_self=False):
    """A state whose only mismatch is i cannot have a local cycle through i."""
    for state in range(1 << n):
        for i in range(n):
            fixed = variables.id(("fixed face", (i,), state))
            output = output_literal(variables, i, state, fold_self)
            cnf.append([-fixed, -output if state >> i & 1 else output])
            for j in range(n):
                if j != i:
                    forward = variables.id(("preorder", state, i, j))
                    backward = variables.id(("preorder", state, j, i))
                    cnf.append([-fixed, -forward, -backward])


def add_negative_guards(cnf, variables, literal, n):
    """At the target's zero-face witness, a negative parent needs a false literal."""
    for source, target in permutations(range(n), 2):
        guards = []
        for j in range(n):
            if j in (source, target):
                continue
            for sign in (0, 1):
                guard = variables.id(("negative edge guard", source, target, j, sign))
                guards.append(guard)
                cnf.append([-guard, literal(source, j, sign)])
                cnf.append([-guard, -literal(target, j, sign)])
        # Target and source are both zero at this witness. A negative
        # target input holds in the source row and a positive one is
        # excluded by disjoint positive descendant cones.
        cnf.append([-literal(target, source, 0), *guards])


def add_symbolic_faces(cnf, variables, literal, n, max_size, cut_cycles):
    """Give each restriction a symbolic fixed point instead of listing the states."""
    for size in range(1, max_size + 1):
        for clamped in combinations(range(n), size):
            for values in product((0, 1), repeat=size):
                face = tuple(zip(clamped, values))
                fixed = dict(face)
                x = [variables.id(("symbolic face coordinate", face, i)) for i in range(n)]
                for i, bit in face:
                    cnf.append([x[i] if bit else -x[i]])
                sole_wrong = clamped[0] if size == 1 and cut_cycles else None
                reachable = []
                successors = []
                if sole_wrong is not None:
                    reachable = [variables.id(("symbolic face local reach", face, i)) for i in range(n)]
                    cnf.append([reachable[sole_wrong]])
                    if not fixed[sole_wrong]:
                        for i in range(n):
                            if i != sole_wrong:
                                ancestor = variables.id(("global order", i, sole_wrong))
                                cnf.extend(([-ancestor, x[i]], [-ancestor, -reachable[i]]))

                for i in range(n):
                    if i in fixed and size != 1 and not reachable:
                        continue
                    unsatisfied = []
                    for j in range(n):
                        if i == j:
                            continue
                        negative, positive = literal(i, j, 0), literal(i, j, 1)
                        if j in fixed:
                            unsatisfied.append((j, negative if fixed[j] else positive))
                            continue
                        miss = variables.id(("symbolic face miss", face, i, j))
                        bit = x[j]
                        cnf.extend((
                            [-miss, negative, positive], [-miss, -negative, bit],
                            [-miss, -positive, -bit], [-negative, -bit, miss],
                            [-positive, bit, miss],
                        ))
                        unsatisfied.append((j, miss))

                    if size == 1 and i in fixed:
                        # A global fixed point is forbidden, so the clamped
                        # output is the opposite of its prescribed value.
                        if fixed[i]:
                            cnf.append([miss for _, miss in unsatisfied])
                        else:
                            cnf.extend([-miss] for _, miss in unsatisfied)
                    elif i not in fixed:
                        cnf.extend([-x[i], -miss] for _, miss in unsatisfied)
                        cnf.append([x[i], *(miss for _, miss in unsatisfied)])

                    if reachable:
                        # Paths out of the sole disagreement cannot reach it
                        # again. An arc is active when all other literals hold.
                        for j in range(n):
                            if j == i:
                                continue
                            blockers = [miss for source, miss in unsatisfied if source != j]
                            for sign in (0, 1):
                                arc = literal(i, j, sign)
                                clause = [-reachable[j], -arc, *blockers]
                                if i != sole_wrong:
                                    clause.append(reachable[i])
                                cnf.append(clause)
                                if j == sole_wrong:
                                    successor = variables.id(("symbolic face successor", face, i, sign))
                                    cnf.append([-successor, arc])
                                    cnf.extend([-successor, -miss] for miss in blockers)
                                    successors.append(successor)
                if reachable:
                    # Flipping the only disagreement cannot give a fixed
                    # point. With no self-input, another row must change.
                    cnf.append(successors)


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
    parser.add_argument("--height-order", action="store_true")
    parser.add_argument("--singleton-scc", action="store_true")
    parser.add_argument("--fold-self", action="store_true")
    parser.add_argument("--symbolic-faces", action="store_true")
    parser.add_argument("--negative-guards", action="store_true")
    parser.add_argument("--dimacs", type=Path)
    args = parser.parse_args()
    if args.face_case is not None and (args.root_case is None or args.baseline):
        parser.error("--face-case needs --root-case and an anchored run")
    if args.singleton_scc and not args.fixed_faces:
        parser.error("--singleton-scc requires singleton face witnesses")

    start = time.monotonic()
    inside = args.position == "inside"
    cnf, literal, variables = build(
        args.n, True, 3, unary_duplicates=True, normalize_unary=True,
        positive_order=False, fixed_face_size=0 if args.symbolic_faces else args.fixed_faces,
        disjoint_positive_descendants=True,
        fold_self=args.fold_self,
    )
    root_constraints(cnf, literal, args.n, args.degree, inside)
    if args.negative_closure:
        add_negative_closure(cnf, variables, literal, args.n)
    if args.short_cycles:
        add_short_cycles(cnf, variables, literal, args.n, args.short_cycles)
    if args.negative_guards:
        add_negative_guards(cnf, variables, literal, args.n)
    if args.symbolic_faces:
        add_symbolic_faces(cnf, variables, literal, args.n, args.fixed_faces, args.singleton_scc)
    elif args.singleton_scc:
        add_singleton_scc(cnf, variables, args.n, args.fold_self)
    height_order = add_height_order(cnf, variables, literal, args.n) if args.height_order else None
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
                                     args.baseline, args.face_case, height_order, args.fold_self))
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
