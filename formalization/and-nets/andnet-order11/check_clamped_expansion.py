"""Check the exact singleton-clamped expansion on all ordered four-vertex AND DAGs of positive arcs."""

import argparse
from itertools import product


def ancestor_mask(target, positive, stop=None):
    seen = 1 << target
    todo = [target]
    while todo:
        vertex = todo.pop()
        for parent in positive[vertex]:
            if parent != stop and not seen & (1 << parent):
                seen |= 1 << parent
                todo.append(parent)
    return seen


def guard_clauses_by_root(n):
    from expanded_zero import add_expanded_one_guards
    from pysat.formula import IDPool

    variables = IDPool()
    clauses = []

    def literal(target, source, sign):
        return variables.id(("input", target, source, sign))

    add_expanded_one_guards(clauses, variables, literal, n)
    by_root = [[] for _ in range(n)]
    for clause in clauses:
        root = variables.obj(abs(clause[0]))[1][0][0]
        by_root[root].append([(value > 0, variables.obj(abs(value))) for value in clause])
    return by_root


def guards_hold(clauses, state, selected, ancestors):
    def truth(symbol):
        match symbol:
            case ("input", target, source, sign):
                return selected[source, target] == sign
            case ("symbolic bit", _, vertex):
                return bool(state & (1 << vertex))
            case ("global order", source, target):
                return bool(ancestors[target] & (1 << source))
            case _:
                raise ValueError(f"Unknown guard variable {symbol!r}")

    return all(any(sign == truth(symbol) for sign, symbol in clause) for clause in clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-guards", action="store_true")
    args = parser.parse_args()
    n = 4
    vertices = range(n)
    edges = [(j, i) for i in vertices for j in vertices if i != j]
    guards = guard_clauses_by_root(n) if args.check_guards else None
    networks = 0
    witnesses = [0, 0]
    for signs in product(*[(-1, 0, 1) if j < i else (-1, 0) for j, i in edges]):
        selected = dict(zip(edges, signs)) if guards is not None else None
        networks += 1
        positive = [[] for _ in vertices]
        negative = [0] * n
        for (j, i), sign in zip(edges, signs):
            if sign == 1:
                positive[i].append(j)
            elif sign == 0:
                negative[i] |= 1 << j
        ancestors = [ancestor_mask(i, positive) for i in vertices]
        restricted = {}
        for root in vertices:
            for i in vertices:
                allowed = ancestor_mask(i, positive, stop=root)
                inhibitors = 0
                for a in vertices:
                    if allowed & (1 << a):
                        inhibitors |= negative[a]
                restricted[root, i] = inhibitors
        for x in range(1 << n):
            output = sum(1 << i for i in vertices
                         if not (x & negative[i]) and all(x & (1 << j) for j in positive[i]))
            wrong = x ^ output
            if wrong.bit_count() != 1:
                continue
            root = wrong.bit_length() - 1
            root_bit = (x >> root) & 1
            witnesses[root_bit] += 1
            if guards is not None and root_bit and not guards_hold(guards[root], x, selected, ancestors):
                raise ValueError(("one-face guard", positive, negative, x, root))
            for i in vertices:
                clamped_zero_ancestor = (not root_bit and i != root
                                         and bool(ancestors[i] & (1 << root)))
                expected = not clamped_zero_ancestor and not (restricted[root, i] & x)
                if expected != bool(output & (1 << i)):
                    raise ValueError((positive, negative, x, root, i))
    print(f"{networks} networks, {witnesses[0]} zero-root and {witnesses[1]} "
          "one-root singleton witnesses agree with the exact expansion.")
    if guards is not None:
        print(f"All {sum(map(len, guards))} emitted guard clauses hold for the one-clamped witnesses.")


if __name__ == "__main__":
    main()
