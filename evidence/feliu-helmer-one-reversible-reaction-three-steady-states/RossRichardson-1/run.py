"""Exact replay of the mixed-sign subfamily argument in README.md."""

import json
from fractions import Fraction
from math import comb


def choose(n, k):
    """Coefficient of degree k in (1+z)^n, extended by zero."""
    return comb(n, k) if 0 <= k <= n else 0


def variations(values):
    signs = [value > 0 for value in values if value]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def check_coefficients(m, q, d, a, b, k):
    degree = m + q
    reverse_degree = m + d
    if reverse_degree > degree:
        coefficients = [
            k * choose(degree - 1, j) + (k - 1) * choose(degree - 1, j - 1)
            + (a if j == m else 0)
            for j in range(degree + 1)
        ]
        assert variations(coefficients) <= 3
        for _ in range(reverse_degree - degree):
            expanded = [left + right for left, right in
                        zip([0] + coefficients, coefficients + [0])]
            assert variations(expanded) <= variations(coefficients)
            coefficients = expanded
        assert coefficients[-1] == k - 1 < 0
        coefficients[-1] -= b
        assert variations(coefficients) <= 3
        return

    baseline = []
    actual = []
    for j in range(degree + 1):
        linear = k * choose(degree - 1, j) + (k - 1) * choose(degree - 1, j - 1)
        reverse = b * choose(degree - reverse_degree, j - reverse_degree)
        coefficient = linear - reverse + (a if j == m else 0)
        binomial = choose(degree, j)
        normalized = k - Fraction(j, degree) - b * Fraction(
            choose(j, reverse_degree), choose(degree, reverse_degree)
        )
        assert coefficient / binomial == normalized + (a / binomial if j == m else 0)
        baseline.append(normalized)
        actual.append(coefficient)
    assert all(left > right for left, right in zip(baseline, baseline[1:]))
    assert variations(actual) <= 3


def check_attainment(m, q, d):
    a = Fraction(1 << (m + q + 1))
    b = Fraction(1)
    s = 1 / (4 * a)
    k = s / 2

    def residual(t):
        return a * t**m * (1 - t)**q - b * t**(m + d) + k - t

    points = (Fraction(0), s, Fraction(1, 2), Fraction(1))
    values = tuple(map(residual, points))
    assert values[0] > 0 > values[1]
    assert values[2] > 0 > values[3]
    check_coefficients(m, q, d, a, b, k)


def main():
    cases = [(m, q, d) for m in range(2, 11)
             for q in range(1, 11) for d in range(1, 11)]
    cases.extend(((31, 12, 3), (38, 37, 48)))
    for m, q, d in cases:
        check_attainment(m, q, d)
        check_coefficients(m, q, d, Fraction(1, 7), Fraction(11, 3), Fraction(3, 5))
    print(f"Exact coefficient and root-bracket checks passed for {len(cases)} exponent triples.")
    print(json.dumps({"interval": ["3", "3"]}))


if __name__ == "__main__":
    main()
