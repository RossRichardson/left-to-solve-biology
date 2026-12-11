"""Exact positive equilibria of the abstract cubic at the base point of PR 229."""

from fractions import Fraction as Q
from itertools import permutations
from math import prod


# Coefficients (f_ij, g_ij) of x^i y^j at commit 02695a3cb982c2b04ff7a4eeaf04ce212aef4029.
COEFFICIENTS = {
    (0, 0): (1081086525618913403, 653329452003241809),
    (0, 1): (360444214841654497, -4010941846729730294),
    (0, 2): (553600031587844241, 3353383064606061238),
    (0, 3): (703320440003080306, -1274631129338992447),
    (1, 0): (-2514900199035894706, 1073822061407504867),
    (1, 1): (-1995596737883997476, -164538600140161888),
    (1, 2): (-2216872698197085159, 2173510814498416103),
    (2, 0): (2730993424527893444, 502062423468826077),
    (2, 1): (2628392209551583897, -3054413923322085159),
    (3, 0): (-1330467211013992447, 748417683546919694),
}
CENTRES = [(933791, 1073636), (1000000, 1000000), (1225014, 1156832),
           (1447265, 1838372), (2202098, 1188709)]
SCALE = 10**6
RAD = Q(1, 100000)


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def eval_poly(f, x):
    out = 0
    for coeff in reversed(f):
        out = out * x + coeff
    return out


def resultant_at(field, x):
    rows = []
    for component in range(2):
        poly = [sum(pair[component] * x**i for (i, j), pair in field.items() if j == power)
                for power in range(4)]
        for shift in range(3):
            rows.append([0] * shift + poly + [0] * (2 - shift))
    total = 0
    for perm in permutations(range(6)):
        inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:])
        total += (-1)**inversions * prod(rows[i][j] for i, j in enumerate(perm))
    return total


def resultant(field):
    # Each cubic's degree-j coefficient in y has degree at most 3-j in x.
    # A nonzero Sylvester determinant term picks six entries of total y-degree
    # (0+...+5) - 2*(0+1+2) = 9, hence has degree in x at most 18-9.
    differences = [resultant_at(field, x) for x in range(10)]
    coeffs = [0] * 10
    basis = [1]
    for j in range(10):
        for i, coeff in enumerate(basis):
            coeffs[i] += differences[0] * coeff
        differences = [Q(b - a, j + 1) for a, b in zip(differences, differences[1:])]
        basis = [a - j*b for a, b in zip([0] + basis, basis + [0])]
    assert eval_poly(coeffs, 10) == resultant_at(field, 10)
    return trim(coeffs)


def check_projections(field, centers):
    poly = resultant(field)
    seq = [poly, [i * c for i, c in enumerate(poly) if i]]
    while True:
        f, g = list(seq[-2]), seq[-1]
        while len(f) >= len(g):
            shift = len(f) - len(g)
            coefficient = Q(f[-1], g[-1])
            for j, c in enumerate(g):
                f[shift + j] -= coefficient * c
            trim(f)
        if not f:
            break
        seq.append([-c for c in f])
    assert len(seq[-1]) == 1 and poly[0] != 0
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    assert variations([f[0] for f in seq]) - variations([f[-1] for f in seq]) == 5
    for c in centers:
        assert eval_poly(poly, c - RAD) * eval_poly(poly, c + RAD) < 0


def bounds(field, center, radius):
    # All coordinate boxes are positive, so every individual monomial is monotone.
    x, y = center
    lo = hi = 0
    for (i, j), w in field.items():
        a = w * (x - radius)**i * (y - radius)**j
        b = w * (x + radius)**i * (y + radius)**j
        lo += min(a, b)
        hi += max(a, b)
    return lo, hi


def check_box(f, g, center):
    jac = []
    for poly in (f, g):
        jac.append([{(i - 1, j): i*w for (i, j), w in poly.items() if i},
                    {(i, j - 1): j*w for (i, j), w in poly.items() if j}])
    (a, b), (c, d) = [[bounds(t, center, 0)[0] for t in row] for row in jac]
    det = a*d - b*c
    inverse = ((d/det, -b/det), (-c/det, a/det))
    fields = [bounds(t, center, 0)[0] for t in (f, g)]
    rays = [[max(abs(v - bounds(t, center, 0)[0]) for v in bounds(t, center, RAD))
             for t in row] for row in jac]
    for row in inverse:
        derivative_bound = sum(abs(row[i]) * sum(rays[i]) for i in range(2))
        offset = abs(sum(k*w for k, w in zip(row, fields)))
        assert offset + derivative_bound * RAD < RAD
    # The constant-inverse Newton map contracts the closed box into itself.
    tr = a + d
    tr_err = rays[0][0] + rays[1][1]
    ra, rb = rays[0]
    rc, rd = rays[1]
    det_err = abs(a)*rd + abs(d)*ra + ra*rd + abs(b)*rc + abs(c)*rb + rb*rc
    if det < -det_err:
        return "saddle"
    assert det > det_err
    if center == (1, 1):
        assert fields == [0, 0] and tr == 0
        return "trace-zero focus candidate"
    if tr > tr_err:
        assert (tr + tr_err)**2 < 4*(det - det_err)
        return "repelling focus"
    assert tr < -tr_err and (tr + tr_err)**2 > 4*(det + det_err)
    return "attracting node"


def main():
    centers = [(Q(x, SCALE), Q(y, SCALE)) for x, y in CENTRES]
    check_projections(COEFFICIENTS, [x for x, y in centers])
    check_projections({(j, i): pair for (i, j), pair in COEFFICIENTS.items()},
                      [y for x, y in centers])
    f = {key: pair[0] for key, pair in COEFFICIENTS.items()}
    g = {key: pair[1] for key, pair in COEFFICIENTS.items()}
    for x, _ in centers:
        for _, y in centers:
            if (x, y) not in centers:
                assert any(lo > 0 or hi < 0 for lo, hi in
                           (bounds(t, (x, y), RAD) for t in (f, g)))
    for center in centers:
        print(*center, check_box(f, g, center))
    print("Five positive equilibria. All coordinate box radii are 1/100000.")


if __name__ == "__main__":
    main()
