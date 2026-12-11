"""Independent static-cycle verification of the counterexample in biology PR #56."""

from itertools import product


def rules():
    literals = [None] * 12
    for i in range(4):
        a = 4 + 2 * i
        j, k = (i + 1) % 4, (i + 2) % 4
        a_opposite = 4 + 2 * k
        opposite_off = {a_opposite: 0, a_opposite + 1: 0}
        literals[i] = opposite_off
        literals[a] = {i: 1, 5 + 2 * j: 0, **opposite_off}
        literals[a + 1] = {i: 1, a: 1, k: 0, **opposite_off}
    return literals


def image(literals, x):
    return tuple(int(all(x[j] == v for j, v in rule.items())) for rule in literals)


def negative_static_cycles(literals):
    n = len(literals)
    for origin in range(n):
        def walk(path, sign):
            source = path[-1]
            for dest in range(origin, n):
                if source not in literals[dest]:
                    continue
                parity = sign ^ (literals[dest][source] == 0)
                if dest == origin:
                    if parity:
                        yield tuple(path)
                elif dest not in path:
                    yield from walk(path + [dest], parity)

        yield from walk([origin], 0)


def cycle_is_local(literals, cycle):
    # For an edge j -> i, all literals of i other than j must be true.
    # A state realizing all edges exists exactly when these conditions agree.
    required = {}
    for source, dest in zip(cycle, cycle[1:] + cycle[:1]):
        for j, value in literals[dest].items():
            if j == source:
                continue
            if j in required and required[j] != value:
                return False
            required[j] = value
    return True


def analyze(literals, start_number):
    start = tuple((start_number >> i) & 1 for i in range(len(literals)))
    path = []
    state = start
    while state not in path:
        path.append(state)
        successor = image(literals, state)
        assert sum(a != b for a, b in zip(state, successor)) == 1, state
        state = successor
    assert state == start, "starting state did not lie on an attractive cycle"
    cycles = list(negative_static_cycles(literals))
    assert all(not cycle_is_local(literals, c) for c in cycles)
    fixed = sum(image(literals, x) == x for x in product((0, 1), repeat=len(literals)))
    return len(path), len(cycles), fixed


if __name__ == "__main__":
    assert list(negative_static_cycles([{0: 0}])) == [(0,)]
    assert cycle_is_local([{0: 0}], (0,))
    assert not list(negative_static_cycles([{1: 0}, {0: 0}]))
    period, static_cycles, fixed_points = analyze(rules(), 57)
    print(f"Attractive cycle length: {period}")
    print(f"Negative static cycles ruled out locally: {static_cycles}")
    print(f"Fixed points over all 4096 states: {fixed_points}")
