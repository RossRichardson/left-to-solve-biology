"""Exact SAT encoding for a minimal Boolean AND-network counterexample.

For each state, a reflexive preorder contains every active local edge. A
signed edge whose endpoints also link back must agree with a two-colouring
of that preorder class. Transitivity makes every local directed cycle
internal to one class, so the cycle has even sign parity. Conversely,
topologically ordering the local SCCs and colouring each SCC satisfies
these constraints whenever no local negative cycle exists.
"""

import argparse
import json
import time
from itertools import combinations, permutations, product

from dimacs import CNF, IDPool


def output_literal(variables, target, state, fold_self=False):
    if fold_self:
        state &= ~(1 << target)
    return variables.id(("output", target, state))


def build(n, prune, max_face_size, unary_duplicates=False, local=True,
          normalize_unary=False, positive_order=True, fixed_face_size=0, source_escape=False,
          disjoint_positive_descendants=False, fold_self=False, emit_outputs=True):
    if not emit_outputs and (local or fixed_face_size):
        raise ValueError("state-local edges and enumerated faces require output constraints")
    variables = IDPool()
    cnf = CNF()

    def L(target, source, bit):
        return variables.id(("literal", target, source, bit))

    def Z(target, state):
        return output_literal(variables, target, state, fold_self)

    for i in range(n):
        for j in range(n):
            zero, one = L(i, j, 0), L(i, j, 1)
            cnf.append([-zero, -one])
            if j == i:
                cnf.append([-zero])
                cnf.append([-one])
            elif prune and positive_order and j > i:
                # A minimal counterexample has no all-positive global
                # cycle. Relabel by a topological order of positive arcs.
                cnf.append([-one])
        cnf.append([L(i, j, s) for j in range(n) if i != j for s in (0, 1)])

    if prune and (not positive_order or source_escape or disjoint_positive_descendants):
        # An auxiliary transitive order allows a different canonical labelling
        # while still ruling out a positive global cycle.
        precedes = {(j, i): variables.id(("global order", j, i))
                    for j, i in permutations(range(n), 2)}
        for (j, i), before in precedes.items():
            cnf.append([-L(i, j, 1), before])
            if j < i:
                cnf.append([-before, -precedes[i, j]])
        for j, i, k in permutations(range(n), 3):
            cnf.append([-precedes[j, i], -precedes[i, k], precedes[j, k]])
        if source_escape:
            # An all-negative row needs a negative parent outside its positive
            # reach. An exact positive transitive closure realizes all of these
            # incomparable pairs at once when the necessary condition holds.
            for i in range(n):
                parents = [j for j in range(n) if j != i]
                escapes = []
                for j in parents:
                    flag = variables.id(("source escape", i, j))
                    escapes.append(flag)
                    cnf.append([-flag, L(i, j, 0)])
                    cnf.append([-flag, -precedes[i, j]])
                cnf.append([*(L(i, j, 1) for j in parents), *escapes])
        if disjoint_positive_descendants:
            # Include each endpoint itself among its positive descendants.
            # A negative edge cannot join two vertices with a common
            # descendant. See the clamped-face argument in the README.
            for source, target in precedes:
                for descendant in range(n):
                    cnf.append([-L(target, source, 0), *(
                        -precedes[i, descendant] for i in (source, target) if i != descendant
                    )])

    if prune:
        for j in range(n):
            cnf.append([L(i, j, 0) for i in range(n) if i != j])
            positive_uses = [L(i, j, 1) for i in range(n) if i != j]
            inputs = [L(j, i, s) for i in range(n) if i != j for s in (0, 1)]
            # Either no single literal is the complete row, or j has a
            # positive outgoing edge. Every row is nonempty.
            for literal in inputs:
                cnf.append([-literal, *[l for l in inputs if l != literal], *positive_uses])
            if normalize_unary:
                for i in range(n):
                    if i == j:
                        continue
                    negative_literal = L(j, i, 0)
                    cnf.append([-negative_literal, *[l for l in inputs if l != negative_literal]])

    if prune and unary_duplicates:
        # A unary row can be substituted even with mixed outgoing signs,
        # unless some caller uses both the eliminated literal and its
        # identical substituted literal, and another caller uses the
        # opposite outgoing sign. See the unary substitution argument.
        for v in range(n):
            for parent in range(n):
                if parent == v:
                    continue
                for sign in (0, 1):
                    witnesses = []
                    for outgoing_sign in (0, 1):
                        w = variables.id(("unarycase", v, parent, sign, outgoing_sign))
                        witnesses.append(w)
                        cnf.append([-w, *[L(i, v, 1 - outgoing_sign)
                                             for i in range(n) if i != v]])
                        aligned = []
                        required_parent = sign if outgoing_sign else 1 - sign
                        for i in range(n):
                            if i in (v, parent):
                                continue
                            a = variables.id(("unaryalign", v, parent, sign, outgoing_sign, i))
                            aligned.append(a)
                            cnf.append([-a, L(i, v, outgoing_sign)])
                            cnf.append([-a, L(i, parent, required_parent)])
                        cnf.append([-w, *aligned])
                    other_inputs = [L(v, j, b) for j in range(n) if j != v
                                    for b in (0, 1) if (j, b) != (parent, sign)]
                    cnf.append([-L(v, parent, sign), *other_inputs, *witnesses])

    if prune:
        # No proper coordinate face may be invariant in a minimal
        # counterexample. A fixed point of the restricted net would extend.
        for size in range(2, min(n - 1, max_face_size) + 1):
            for clamped in combinations(range(n), size):
                free = set(range(n)).difference(clamped)
                for values in product((0, 1), repeat=size):
                    misses_face = []
                    for i, value in zip(clamped, values):
                        conflicting = [L(i, j, 1 - v) for j, v in zip(clamped, values) if j != i]
                        if value:
                            misses_face.extend(conflicting)
                            misses_face.extend(L(i, j, b) for j in sorted(free) for b in (0, 1))
                        else:
                            # At least one point in this face gives output 1
                            # iff no chosen literal conflicts with the clamping.
                            witness = variables.id(("face_row", clamped, values, i))
                            misses_face.append(witness)
                            for clause in conflicting:
                                cnf.append([-witness, -clause])
                            cnf.append([witness, *conflicting])
                    cnf.append(misses_face)

        # Fixing a proper face gives a smaller AND-net with no negative local
        # cycle, so it must have a fixed point within that face.
        for size in range(1, min(n - 1, fixed_face_size) + 1):
            for clamped in combinations(range(n), size):
                free = [i for i in range(n) if i not in clamped]
                mask = sum(1 << i for i in clamped)
                by_face = {}
                for x in range(1 << n):
                    witness = variables.id(("fixed face", clamped, x))
                    by_face.setdefault(x & mask, []).append(witness)
                    for i in free:
                        agrees = Z(i, x) if x >> i & 1 else -Z(i, x)
                        cnf.append([-witness, agrees])
                cnf.extend(by_face.values())

    if not emit_outputs:
        return cnf, L, variables

    for state in range(1 << n):
        x = [(state >> i) & 1 for i in range(n)]
        outputs = [Z(i, state) for i in range(n)]
        cnf.append([out if bit == 0 else -out for out, bit in zip(outputs, x)])
        if local:
            order = [[variables.id(("preorder", state, j, i)) if j != i else None
                      for i in range(n)] for j in range(n)]
            colors = [variables.id(("color", state, i)) for i in range(n)]
            for j, i, k in permutations(range(n), 3):
                cnf.append([-order[j][i], -order[i][k], order[j][k]])
        for i in range(n):
            if not fold_self or not x[i]:
                incompatible = [L(i, j, 1-bit) for j, bit in enumerate(x) if i != j]
                z = outputs[i]
                for lit in incompatible:
                    cnf.append([-z, -lit])
                cnf.append([z, *incompatible])
            if not local:
                continue
            for j in range(n):
                if j == i:
                    continue
                for bit in (0, 1):
                    if prune and positive_order and j > i and bit == 1:
                        continue
                    satisfied_state = (state & ~(1 << j)) | (bit << j)
                    conditions = [-L(i, j, bit), -Z(i, satisfied_state)]
                    cnf.append([*conditions, order[j][i]])
                    internal = [*conditions, -order[i][j]]
                    left, right = colors[j], colors[i]
                    if bit == 1:  # positive signed edge
                        cnf.append([*internal, -left, right])
                        cnf.append([*internal, left, -right])
                    else:
                        cnf.append([*internal, left, right])
                        cnf.append([*internal, -left, -right])
    return cnf, L, variables


def check_witness(model, L, n):
    """Recheck candidate without using the SAT auxiliary variables."""
    chosen = set(model)
    rules = [{j: b for j in range(n) for b in (0, 1) if L(i, j, b) in chosen}
             for i in range(n)]
    print(json.dumps({"rules": rules}), flush=True)
    values = []
    for state in range(1 << n):
        out = sum((1 << i) for i, rule in enumerate(rules)
                  if all((state >> j) & 1 == b for j, b in rule.items()))
        assert out != state, state
        values.append(out)
    for state, out in enumerate(values):
        adj = [[] for _ in range(n)]
        for j in range(n):
            other = values[state ^ (1 << j)]
            for i in range(n):
                if (out ^ other) & (1 << i):
                    adj[j].append((i, ((out >> i) ^ (state >> j)) & 1))
        for start in range(n):
            found = {(start, 0)}
            stack = [(start, 0)]
            while stack:
                j, parity = stack.pop()
                for i, sign in adj[j]:
                    target = (i, parity ^ sign)
                    if target not in found:
                        found.add(target)
                        stack.append(target)
            assert (start, 1) not in found, (state, start)


def main():
    from pysat.solvers import Solver

    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=range(2, 10))
    parser.add_argument("--without-pruning", action="store_true")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--dimacs")
    parser.add_argument("--faces", type=int, default=3)
    parser.add_argument("--unary-duplicates", action="store_true")
    parser.add_argument("--normalize-unary", action="store_true")
    args = parser.parse_args()
    begin = time.monotonic()
    cnf, literal, _ = build(args.n, not args.without_pruning, args.faces, args.unary_duplicates,
                            normalize_unary=args.normalize_unary)
    print(f"n={args.n}: {cnf.nv} variables, {len(cnf.clauses)} clauses", flush=True)
    if args.dimacs:
        cnf.to_file(args.dimacs)
    with Solver(name=args.solver, bootstrap_with=cnf.clauses) as solver:
        satisfied = solver.solve()
        if satisfied:
            check_witness(solver.get_model(), literal, args.n)
        print(f"n={args.n}: {'SAT' if satisfied else 'UNSAT'} ({time.monotonic()-begin:.2f}s)", flush=True)
        print(solver.accum_stats(), flush=True)


if __name__ == "__main__":
    main()
