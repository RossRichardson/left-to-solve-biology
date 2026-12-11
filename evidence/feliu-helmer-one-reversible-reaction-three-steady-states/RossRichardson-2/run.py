"""Exact checks for the signed-flux concavity proof in README.md."""

import json
from fractions import Fraction as Q
from math import prod


def multiply(left, right):
    return [sum(left[j] * right[i - j] for j in range(i + 1))
            for i in range(len(left))]


def power(series, exponent):
    size = len(series)
    if exponent < 0:
        inverse = [1 / series[0]]
        for i in range(1, size):
            inverse.append(-sum(series[j] * inverse[i-j] for j in range(1, i+1))
                           / series[0])
        return power(inverse, -exponent)
    result = [Q(1)] + [Q(0)] * (size - 1)
    for _ in range(exponent):
        result = multiply(result, series)
    return result


def constant_log_derivatives(series):
    c0, c1, c2, c3 = series
    return (c1/c0, 2*c2/c0-(c1/c0)**2,
            6*c3/c0-6*c2*c1/c0**2+2*(c1/c0)**3)


def check_derivatives(a, b, k, u):
    directions = [1 if y > x else -1 for x, y in zip(a, b)]
    base = [rate + sign*u for rate, sign in zip(k, directions)]
    factors = [[x, Q(sign), Q(0), Q(0)] for x, sign in zip(base, directions)]
    p = [Q(1), Q(0), Q(0), Q(0)]
    r = p.copy()
    for factor, ai, bi in zip(factors, a, b):
        p = multiply(p, power(factor, ai))
        r = multiply(r, power(factor, bi-ai))
    # Choose one rational positive rate ratio with R(u)=2/5.
    r = [Q(2, 5) * x / r[0] for x in r]
    r0, r1, r2, r3 = r[0], r[1], 2*r[2], 6*r[3]
    assert r1 > 0 and r2 >= 0 and r3 >= 0

    s = 1 - r0
    v = r1/s
    dv = r2/s+(r1/s)**2
    ddv = r3/s + 3*r1*r2/s**2 + 2*(r1/s)**3
    lg = multiply(p, [s] + [-value for value in r[1:]])
    lg = multiply(lg, power([u, Q(1), Q(0), Q(0)], -1))
    l1, l2, l3 = constant_log_derivatives(lg)

    expected_h = sum(ai*sign*u/x for ai, sign, x in zip(a, directions, base)) - u*v - 1
    expected_h2 = -sum(2*ai*rate/x**3 for ai, rate, x in zip(a, k, base))
    expected_h2 -= 2*dv + u*ddv
    assert u*l1 == expected_h
    assert 2*l2 + u*l3 == expected_h2 < 0


def check_attainment(a, b):
    up = [i for i, (ai, bi) in enumerate(zip(a, b)) if ai < bi]
    down = [i for i, (ai, bi) in enumerate(zip(a, b)) if ai > bi]
    m = sum(a[i] for i in up)
    q = sum(a[i] for i in down)
    assert m >= 2
    forward = Q(2**(m+q+1))
    s = 1/(4*forward)
    k = s/2
    points = (Q(0), s, Q(1, 2), Q(1) if down else forward+1)

    def residual(t):
        coordinates = [t if ai < bi else 1-t for ai, bi in zip(a, b)]
        return (forward * prod(x**ai for x, ai in zip(coordinates, a))
                - prod(x**bi for x, bi in zip(coordinates, b)) + k - t)

    a0, a1, a2, a3 = map(residual, points)
    assert a0 > 0 > a1 and a2 > 0 > a3


def main():
    cases = (
        ((2,), (3,), (Q(1),)),
        ((1, 4), (4, 2), (Q(2), Q(3))),
        ((0, 3, 1, 2), (2, 0, 4, 0), (Q(2), Q(5), Q(7), Q(11))),
        ((0, 1, 2), (1, 2, 4), (Q(3, 2), Q(3), Q(4))),
    )
    checks = 0
    for a, b, k in cases:
        for u in (Q(1, 37), Q(2, 5), Q(3, 4)):
            check_derivatives(a, b, k, u)
            check_derivatives(b, a, k, u)
            checks += 2
    for a, b in (
        ((2,), (3,)), ((2, 4), (3, 2)), ((2, 3, 1, 2), (3, 0, 4, 0)),
        ((1, 1, 2), (2, 3, 4)),
    ):
        check_attainment(a, b)
    for x in (1, 2, 3):
        assert 6*x**2 - x**3 - 11*x + 6 == 0
    print(f"{checks} exact derivative checks and four attaining families passed.")
    print(json.dumps({"interval": ["3", "3"]}))


if __name__ == "__main__":
    main()
