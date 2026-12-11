"""Compare labeled second rows and face witnesses to the order-ten cube generator."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def subsets(vertices):
    for size in range(len(vertices) + 1):
        for subset in combinations(sorted(vertices), size):
            yield frozenset(subset)


def orbit(others_inside, others_outside, second, negative, positive_root, ones):
    # Root, second vertex and the two root-input classes are distinguished.
    # Other vertices are interchangeable iff their two membership bits agree.
    return (
        positive_root,
        len(others_inside & negative),
        len(others_outside & negative),
        len(others_outside & negative & ones),
        len((others_outside - negative) & ones),
        second in ones,
    )


def check_degree(n, degree, inside, second_row_cases, face_cases):
    parents = frozenset(range(1, degree + 1))
    outside = frozenset(range(degree + 1, n))
    second = min(parents if inside else outside)
    others_inside = parents - {second}
    others_outside = outside - {second}
    anchors = [ones for ones in subsets(outside) if ones]

    expected = set()
    for negative in subsets(others_inside | others_outside):
        for positive_root in (False, True):
            # A positive root input on an inside row gives a local negative 2-cycle.
            if inside and positive_root:
                continue
            if not positive_root and len(negative) < degree:
                continue
            for ones in anchors:
                output = not positive_root and not (negative & ones)
                if (second in ones) == output:
                    expected.add(orbit(others_inside, others_outside, second,
                                       negative, positive_root, ones))

    emitted = Counter()
    for row in second_row_cases(n, degree, inside):
        vertex, negative, positive_root, _ = row
        if vertex != second:
            raise ValueError(f"Unexpected second vertex {vertex}, expected {second}")
        if not negative <= (others_inside | others_outside):
            raise ValueError(f"Invalid negative inputs {negative}")
        for state, refined in face_cases(degree, row):
            ones = frozenset(i for i in range(n) if state & (1 << i))
            if state >= 1 << n or not ones or not ones <= outside:
                raise ValueError(f"Invalid zero-face anchor {state}")
            inside_blocks, outside_blocks = refined[3]
            expected_blocks = [others_inside & negative, others_inside - negative]
            for group in (others_outside & negative, others_outside - negative):
                expected_blocks.extend((group & ones, group - ones))
            if [set(group) for group in (*inside_blocks, *outside_blocks)] != expected_blocks:
                raise ValueError(f"Incorrect height-order classes at anchor {state}")
            emitted[orbit(others_inside, others_outside, second,
                          negative, positive_root, ones)] += 1

    missing = expected - emitted.keys()
    extra = emitted.keys() - expected
    repeated = {key for key, count in emitted.items() if count != 1}
    if missing or extra or repeated:
        raise ValueError(f"Degree {degree}, inside={inside}: "
                         f"missing={missing}, extra={extra}, repeated={repeated}")
    return len(expected)


def main():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "andnet-outgoing"))
    from sat_face_cases import face_cases
    from sat_root_cases import second_row_cases

    n = 10
    total = 0
    print("degree  inside  outside")
    for degree in range(2, n):
        inside = check_degree(n, degree, True, second_row_cases, face_cases)
        outside = (check_degree(n, degree, False, second_row_cases, face_cases)
                   if degree < n - 1 else 0)
        print(f"{degree:6}  {inside:6}  {outside:7}")
        total += inside + outside
    if total != 1808:
        raise ValueError(f"Expected 1808 total cases, counted {total}")
    print(f"Verified {total} second-row and anchor orbits.")


if __name__ == "__main__":
    main()
