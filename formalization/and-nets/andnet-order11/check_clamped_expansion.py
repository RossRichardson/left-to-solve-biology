"""Check the exact singleton-clamped expansion on all ordered four-vertex AND DAGs of positive arcs."""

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


def main():
    n = 4
    vertices = range(n)
    edges = [(j, i) for i in vertices for j in vertices if i != j]
    networks = 0
    witnesses = [0, 0]
    for signs in product(*[(-1, 0, 1) if j < i else (-1, 0) for j, i in edges]):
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
            for i in vertices:
                clamped_zero_ancestor = (not root_bit and i != root
                                         and bool(ancestors[i] & (1 << root)))
                expected = not clamped_zero_ancestor and not (restricted[root, i] & x)
                if expected != bool(output & (1 << i)):
                    raise ValueError((positive, negative, x, root, i))
    print(f"{networks} networks, {witnesses[0]} zero-root and {witnesses[1]} "
          "one-root singleton witnesses agree with the exact expansion.")


if __name__ == "__main__":
    main()
