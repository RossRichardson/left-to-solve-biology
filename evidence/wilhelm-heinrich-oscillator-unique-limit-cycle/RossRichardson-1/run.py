#!/usr/bin/env python3
"""Certificate: the normalized Wilhelm-Heinrich system X' = X(1-Y), Y' = b(Z-Y), Z' = c(X-Z)
with b, c in [999/2500, 1001/2500] has exactly one periodic orbit.
Based on leandromusser-1, biology PR #126, commit 7d28fdd.  See README.md.  Single file (python -I).
"""

# ===================================================================================================
# Part 1. Ball arithmetic  (ball.py)
# ===================================================================================================
"""Ball (midpoint-radius) arithmetic on numpy float64 arrays with rigorous rounding-error bounds.

A ball (m, r) denotes the set {x : |x - m| <= r} elementwise.  Every operation returns a ball that
contains the exact result for all inputs in the operand balls.  Rounding model: IEEE 754 binary64,
round to nearest (numpy's default), unit roundoff u = 2^-53; every float operation +,-,*,/ has
relative error at most u except for underflow, which is covered by an absolute term ETA per
operation.  Radii are computed in floating point and then multiplied by a factor (1 + c u) that
dominates the accumulated relative rounding error of the radius computation itself, plus an
absolute ETA term, so they are upper bounds.  Sums of n terms (np.sum / matmul in any order, with
or without FMA) have error at most gamma_n * sum |terms|, gamma_n = n u / (1 - n u) (Higham, Thm 3.1).

Only exp is not an arithmetic operation; it is enclosed with mpmath's interval context at 80 bits
and rounded outward to binary64 with an extra ulp.
"""
import math
import numpy as np
import mpmath

U = 2.0 ** -53
ETA = 2.0 ** -1074 * 4
_IV = mpmath.iv
_IV.prec = 80


def _fac(n):
    """Upper bound for 1 + gamma-type factor for a radius made of n rounded operations."""
    return 1.0 + (2 * n + 16) * U


class Ball:
    __slots__ = ('m', 'r')

    def __init__(self, m, r=None):
        self.m = np.asarray(m, dtype=float)
        self.r = np.zeros_like(self.m) if r is None else np.asarray(r, dtype=float)

    # ---------------- construction -------------------------------------------------------
    @staticmethod
    def exact(x):
        return Ball(np.asarray(x, dtype=float), np.zeros(np.shape(x)))

    @staticmethod
    def from_interval(lo, hi):
        lo = np.asarray(lo, float); hi = np.asarray(hi, float)
        m = 0.5 * lo + 0.5 * hi
        r = np.maximum(m - lo, hi - m)
        r = r * _fac(3) + ETA + U * np.abs(m)
        return Ball(m, r)

    @staticmethod
    def rational(p, q):
        """Ball containing p/q (p, q integers)."""
        m = p / q
        return Ball(np.asarray(m), np.asarray(abs(m) * U + ETA))

    def copy(self):
        return Ball(self.m.copy(), self.r.copy())

    @property
    def shape(self):
        return self.m.shape

    def __getitem__(self, idx):
        return Ball(self.m[idx], self.r[idx])

    def __setitem__(self, idx, val):
        if isinstance(val, Ball):
            self.m[idx] = val.m; self.r[idx] = val.r
        else:
            self.m[idx] = val; self.r[idx] = 0.0

    def lo(self):
        return np.nextafter(self.m - self.r, -np.inf)

    def hi(self):
        return np.nextafter(self.m + self.r, np.inf)

    def __repr__(self):
        return 'Ball(%r, %r)' % (self.m, self.r)

    # ---------------- arithmetic -----------------------------------------------------------
    def __neg__(self):
        return Ball(-self.m, self.r)

    def __add__(self, o):
        o = _b(o)
        m = self.m + o.m
        r = (self.r + o.r + U * np.abs(m)) * _fac(3) + ETA
        return Ball(m, r)

    __radd__ = __add__

    def __sub__(self, o):
        o = _b(o)
        m = self.m - o.m
        r = (self.r + o.r + U * np.abs(m)) * _fac(3) + ETA
        return Ball(m, r)

    def __rsub__(self, o):
        return _b(o) - self

    def __mul__(self, o):
        o = _b(o)
        m = self.m * o.m
        r = (np.abs(self.m) * o.r + self.r * np.abs(o.m) + self.r * o.r + U * np.abs(m)) * _fac(6) + ETA
        return Ball(m, r)

    __rmul__ = __mul__

    def recip(self):
        a = np.abs(self.m)
        d = (a - self.r) * (1 - 4 * U) - ETA          # lower bound of |x| over the ball
        if not np.all(d > 0):          # also catches NaN
            raise ZeroDivisionError('reciprocal of a ball containing 0')
        m = 1.0 / self.m
        r = (self.r / (a * d) + U * np.abs(m)) * _fac(4) + ETA
        return Ball(m, r)

    def __truediv__(self, o):
        return self * _b(o).recip()

    def __rtruediv__(self, o):
        return _b(o) * self.recip()

    def abs_hi(self):
        return (np.abs(self.m) + self.r) * _fac(1) + ETA

    def contains_interior(self, o):
        """True if ball o lies in the interior of self (elementwise, all)."""
        o = _b(o)
        lhs = (np.abs(o.m - self.m) + o.r) * _fac(3) + ETA
        return bool(np.all(lhs < self.r * (1 - 4 * U)))

    def union(self, o):
        o = _b(o)
        lo = np.minimum(self.lo(), o.lo()); hi = np.maximum(self.hi(), o.hi())
        return Ball.from_interval(lo, hi)

    def inflate(self, rel, absol):
        return Ball(self.m, self.r * (1 + rel) + absol * np.maximum(1.0, np.abs(self.m)))

    def sum(self, axis=None):
        n = self.m.size if axis is None else self.m.shape[axis]
        m = np.sum(self.m, axis=axis)
        r = (np.sum(self.r, axis=axis) + (n + 2) * U * np.sum(np.abs(self.m), axis=axis)) * _fac(n + 2) + n * ETA
        return Ball(m, r)

    def mid_ball(self):
        return Ball(self.m, np.zeros_like(self.m))


def _b(x):
    if isinstance(x, Ball):
        return x
    x = np.asarray(x, dtype=float)
    return Ball(x, np.zeros_like(x))


def bmatmul(A, B):
    """Ball matrix (or matrix-vector) product."""
    A = _b(A); B = _b(B)
    n = A.m.shape[-1]
    m = A.m @ B.m
    Am = np.abs(A.m)
    r = Am @ B.r + A.r @ (np.abs(B.m) + B.r) + (n + 2) * U * (Am @ np.abs(B.m))
    r = r * _fac(2 * n + 4) + (n + 1) * ETA
    return Ball(m, r)


def bexp(x):
    """Rigorous exp of a ball (elementwise), via mpmath intervals."""
    x = _b(x)
    lo = x.lo().ravel(); hi = x.hi().ravel()
    out_lo = np.empty_like(lo); out_hi = np.empty_like(hi)
    for i in range(lo.size):
        e = _IV.exp(_IV.mpf([float(lo[i]), float(hi[i])]))
        a = float(e.a); b = float(e.b)
        out_lo[i] = np.nextafter(np.nextafter(a, -np.inf), -np.inf)
        out_hi[i] = np.nextafter(np.nextafter(b, np.inf), np.inf)
    return Ball.from_interval(out_lo.reshape(x.m.shape), out_hi.reshape(x.m.shape))


def bconst(p, q=1):
    return Ball.rational(p, q)


def binv_point(Bm):
    """Rigorous enclosure of the inverse of an exact float matrix Bm (numpy)."""
    R = np.linalg.inv(Bm)
    E = Ball.exact(np.eye(Bm.shape[0])) - bmatmul(Ball.exact(R), Ball.exact(Bm))
    delta = np.max(np.sum(E.abs_hi(), axis=1)) * _fac(Bm.shape[0])
    if not delta < 0.5:
        raise ArithmeticError('inverse enclosure failed')
    normR = np.max(np.sum(np.abs(R), axis=1)) * _fac(Bm.shape[0])
    rad = delta / (1 - delta) * normR * _fac(4) + ETA
    return Ball(R, np.full(R.shape, rad))

# ===================================================================================================
# Part 2. Taylor series of the WH field  (whseries.py)
# ===================================================================================================
"""Validated Taylor series for the normalized Wilhelm-Heinrich system in coordinates (u, Y, Z), u = ln X:
   u' = 1 - Y,  Y' = b (Z - Y),  Z' = c (e^u - Z)."""
import numpy as np


# b and c are state variables (series_far_p, series_near_p); PAR only records the box
PAR = {'b': Ball.rational(1999, 5000).union(Ball.rational(2001, 5000)),
       'c': Ball.rational(1999, 5000).union(Ball.rational(2001, 5000))}
SIGN = [1.0]     # +1: forward time, -1: the time-reversed field (used for backward integration)


def gdot(am, ar, bm, br):
    n = am.shape[0]
    G = am.shape[1]
    if n == 0:
        return np.zeros(G), np.zeros(G)
    a0 = am[:, 0:1]; b0 = bm[:, 0:1]; a0r = ar[:, 0:1]; b0r = br[:, 0:1]
    vm = a0 * b0
    vr = np.abs(a0) * b0r + a0r * np.abs(b0) + a0r * b0r
    if G > 1:
        ag = am[:, 1:]; bg = bm[:, 1:]; agr = ar[:, 1:]; bgr = br[:, 1:]
        t1 = a0 * bg; t2 = ag * b0
        gm = t1 + t2
        gr = (np.abs(a0) * bgr + a0r * np.abs(bg) + a0r * bgr
              + np.abs(ag) * b0r + agr * np.abs(b0) + agr * b0r)
        absm = np.concatenate([np.abs(vm), np.abs(t1) + np.abs(t2)], axis=1)
        m = np.concatenate([vm, gm], axis=1)
        r = np.concatenate([vr, gr], axis=1)
    else:
        absm = np.abs(vm); m = vm; r = vr
    M = m.sum(axis=0)
    R = (r.sum(axis=0) + (2 * n + 4) * U * absm.sum(axis=0)) * _fac(2 * n + 8) + (2 * n + 2) * ETA
    return M, R


def scal(c, xm, xr):
    m = c.m * xm
    r = (np.abs(c.m) * xr + c.r * np.abs(xm) + c.r * xr + U * np.abs(m)) * _fac(6) + ETA
    return m, r


def add(am, ar, bm, br, sign=1.0):
    m = am + sign * bm
    r = (ar + br + U * np.abs(m)) * _fac(3) + ETA
    return m, r


def series(y0, N, grad=True):
    d = y0.m.shape[0]
    if d == 4:
        out = series_near(y0, N, grad)
    elif d == 3:
        out = series_far(y0, N, grad)
    elif d == 5:
        out = series_far_p(y0, N, grad)
    elif d == 6:
        out = series_near_p(y0, N, grad)
    else:
        raise ValueError('dimension')
    if SIGN[0] < 0:
        # time reversal: the k-th Taylor coefficient of the reversed solution is (-1)^k y_k (exact)
        out.m[1::2] = -out.m[1::2]
    return out


def series_near(y0, N, grad=True):
    """Blown-up system at E = (1,1,1): (x, y, z) = E + eps (v1, v2, v3), eps' = 0:
       v1' = -v2 - eps v1 v2,  v2' = b (v3 - v2),  v3' = c (v1 - v3).
    Ball (N+1, 4, G), G = 5 if grad else 1."""
    G = 5 if grad else 1
    b = PAR['b']; c = PAR['c']
    V = [[np.zeros((N + 1, G)), np.zeros((N + 1, G))] for _ in range(4)]
    for i in range(4):
        V[i][0][0, 0] = y0.m[i]; V[i][1][0, 0] = y0.r[i]
        if grad:
            V[i][0][0, 1 + i] = 1.0
    W = [np.zeros((N + 1, G)), np.zeros((N + 1, G))]    # W_k = eps v1_k
    Pp = [np.zeros((N + 1, G)), np.zeros((N + 1, G))]   # P_k = [t^k] eps v1 v2
    v1, v2, v3, ep = V
    for k in range(N):
        inv = Ball.rational(1, k + 1)
        m_, r_ = gdot(ep[0][0:1], ep[1][0:1], v1[0][k:k + 1], v1[1][k:k + 1])
        W[0][k] = m_; W[1][k] = r_
        m_, r_ = gdot(W[0][:k + 1], W[1][:k + 1], v2[0][k::-1], v2[1][k::-1])
        Pp[0][k] = m_; Pp[1][k] = r_
        dm, dr = add(-v2[0][k], v2[1][k], Pp[0][k], Pp[1][k], -1.0)
        m_, r_ = scal(inv, dm, dr); v1[0][k + 1] = m_; v1[1][k + 1] = r_
        dm, dr = add(v3[0][k], v3[1][k], v2[0][k], v2[1][k], -1.0)
        dm, dr = scal(b, dm, dr); m_, r_ = scal(inv, dm, dr); v2[0][k + 1] = m_; v2[1][k + 1] = r_
        dm, dr = add(v1[0][k], v1[1][k], v3[0][k], v3[1][k], -1.0)
        dm, dr = scal(c, dm, dr); m_, r_ = scal(inv, dm, dr); v3[0][k + 1] = m_; v3[1][k + 1] = r_
        # eps_{k+1} = 0 (already zero)
    out = Ball(np.zeros((N + 1, 4, G)), np.zeros((N + 1, 4, G)))
    for i in range(4):
        out.m[:, i] = V[i][0]; out.r[:, i] = V[i][1]
    return out


_CST = {}


def _consts(N):
    """Ball constants 1/(k+1), b/(k+1), c/(k+1) for k < N, as arrays of shape (N, 3, 1)."""
    key = (N, float(PAR['b'].m), float(PAR['c'].m))
    if key not in _CST:
        m = np.zeros((N, 3, 1)); r = np.zeros((N, 3, 1))
        for k in range(N):
            inv = Ball.rational(1, k + 1)
            for i, v in enumerate((inv, PAR['b'] * inv, PAR['c'] * inv)):
                m[k, i, 0] = float(v.m); r[k, i, 0] = float(v.r)
        _CST[key] = (m, r)
    return _CST[key]


def series_far(y0, N, grad=True):
    """Ball (N+1, 3, G): Taylor coefficients of the solution through every point of the Ball y0,
    (u, Y, Z) with u' = 1 - Y, Y' = b (Z - Y), Z' = c (e^u - Z);
    G = 4 (value + gradient w.r.t. y(0)) if grad else 1."""
    G = 4 if grad else 1
    Km, Kr = _consts(N)
    Sm = np.zeros((N + 1, 3, G)); Sr = np.zeros((N + 1, 3, G))
    Em = np.zeros((N + 1, G)); Er = np.zeros((N + 1, G))
    Wm = np.zeros((N + 1, G)); Wr = np.zeros((N + 1, G))
    Sm[0, :, 0] = y0.m; Sr[0, :, 0] = y0.r
    if grad:
        Sm[0, :, 1:] = np.eye(3)
    e0 = bexp(Ball(np.array([y0.m[0]]), np.array([y0.r[0]])))
    Em[0, 0] = float(e0.m[0]); Er[0, 0] = float(e0.r[0])
    if grad:
        Em[0, 1] = float(e0.m[0]); Er[0, 1] = float(e0.r[0])
    zero = np.zeros(G)
    for k in range(N):
        # D = [delta_k0 - Y_k, Z_k - Y_k, E_k - Z_k]
        am = np.stack([zero, Sm[k, 2], Em[k]]); ar = np.stack([zero, Sr[k, 2], Er[k]])
        if k == 0:
            am[0, 0] = 1.0
        bm = np.stack([Sm[k, 1], Sm[k, 1], Sm[k, 2]]); br = np.stack([Sr[k, 1], Sr[k, 1], Sr[k, 2]])
        Dm, Dr = add(am, ar, bm, br, -1.0)
        Wm[k] = Dm[0]; Wr[k] = Dr[0]          # (k+1) u_{k+1}
        m = Km[k] * Dm
        r = (np.abs(Km[k]) * Dr + Kr[k] * np.abs(Dm) + Kr[k] * Dr + U * np.abs(m)) * _fac(6) + ETA
        Sm[k + 1] = m; Sr[k + 1] = r
        # E_{k+1} = (1/(k+1)) sum_{j=0}^{k} (j+1) u_{j+1} E_{k-j}
        gm, gr = gdot(Wm[:k + 1], Wr[:k + 1], Em[k::-1], Er[k::-1])
        m = Km[k, 0] * gm
        r = (np.abs(Km[k, 0]) * gr + Kr[k, 0] * np.abs(gm) + Kr[k, 0] * gr + U * np.abs(m)) * _fac(6) + ETA
        Em[k + 1] = m; Er[k + 1] = r
    return Ball(Sm, Sr)


# ---------------------------------------------------------------------------------------------------
# Parameter-extended systems: b and c are state variables with b' = c' = 0, so that the dependence of
# the flow on (b, c) is propagated affinely by the Lohner method (no wrapping from parameter balls).
# ---------------------------------------------------------------------------------------------------
def series_far_p(y0, N, grad=True):
    """Ball (N+1, 5, G): (u, Y, Z, b, c), u' = 1 - Y, Y' = b (Z - Y), Z' = c (e^u - Z), b' = c' = 0.
    G = 6 if grad else 1."""
    d = 5
    G = d + 1 if grad else 1
    Sm = np.zeros((N + 1, d, G)); Sr = np.zeros((N + 1, d, G))
    Em = np.zeros((N + 1, G)); Er = np.zeros((N + 1, G))
    Wm = np.zeros((N + 1, G)); Wr = np.zeros((N + 1, G))
    Sm[0, :, 0] = y0.m; Sr[0, :, 0] = y0.r
    if grad:
        Sm[0, :, 1:] = np.eye(d)
    e0 = bexp(Ball(np.array([y0.m[0]]), np.array([y0.r[0]])))
    Em[0, 0] = float(e0.m[0]); Er[0, 0] = float(e0.r[0])
    if grad:
        Em[0, 1] = float(e0.m[0]); Er[0, 1] = float(e0.r[0])
    bm = Sm[0, 3:4].copy(); br = Sr[0, 3:4].copy()      # (1, G)
    cm = Sm[0, 4:5].copy(); cr = Sr[0, 4:5].copy()
    zero = np.zeros(G)
    for k in range(N):
        inv = Ball.rational(1, k + 1)
        am = np.stack([zero, Sm[k, 2], Em[k]]); ar = np.stack([zero, Sr[k, 2], Er[k]])
        if k == 0:
            am[0, 0] = 1.0
        b2m = np.stack([Sm[k, 1], Sm[k, 1], Sm[k, 2]]); b2r = np.stack([Sr[k, 1], Sr[k, 1], Sr[k, 2]])
        Dm, Dr = add(am, ar, b2m, b2r, -1.0)
        Wm[k] = Dm[0]; Wr[k] = Dr[0]
        m_, r_ = scal(inv, Dm[0], Dr[0]); Sm[k + 1, 0] = m_; Sr[k + 1, 0] = r_
        pm, pr = gdot(bm, br, Dm[1:2], Dr[1:2])
        m_, r_ = scal(inv, pm, pr); Sm[k + 1, 1] = m_; Sr[k + 1, 1] = r_
        pm, pr = gdot(cm, cr, Dm[2:3], Dr[2:3])
        m_, r_ = scal(inv, pm, pr); Sm[k + 1, 2] = m_; Sr[k + 1, 2] = r_
        gm, gr = gdot(Wm[:k + 1], Wr[:k + 1], Em[k::-1], Er[k::-1])
        m_, r_ = scal(inv, gm, gr); Em[k + 1] = m_; Er[k + 1] = r_
    return Ball(Sm, Sr)


def series_near_p(y0, N, grad=True):
    """Ball (N+1, 6, G): (v1, v2, v3, eps, b, c), v1' = -v2 - eps v1 v2, v2' = b (v3 - v2),
    v3' = c (v1 - v3), eps' = b' = c' = 0.  G = 7 if grad else 1."""
    d = 6
    G = d + 1 if grad else 1
    Sm = np.zeros((N + 1, d, G)); Sr = np.zeros((N + 1, d, G))
    Sm[0, :, 0] = y0.m; Sr[0, :, 0] = y0.r
    if grad:
        Sm[0, :, 1:] = np.eye(d)
    em = Sm[0, 3:4].copy(); er = Sr[0, 3:4].copy()
    bm = Sm[0, 4:5].copy(); br = Sr[0, 4:5].copy()
    cm = Sm[0, 5:6].copy(); cr = Sr[0, 5:6].copy()
    Wm = np.zeros((N + 1, G)); Wr = np.zeros((N + 1, G))     # W_k = eps v1_k
    for k in range(N):
        inv = Ball.rational(1, k + 1)
        m_, r_ = gdot(em, er, Sm[k, 0:1], Sr[k, 0:1]); Wm[k] = m_; Wr[k] = r_
        pm, pr = gdot(Wm[:k + 1], Wr[:k + 1], Sm[k::-1, 1], Sr[k::-1, 1])     # [t^k] eps v1 v2
        dm, dr = add(-Sm[k, 1], Sr[k, 1], pm, pr, -1.0)
        m_, r_ = scal(inv, dm, dr); Sm[k + 1, 0] = m_; Sr[k + 1, 0] = r_
        dm, dr = add(Sm[k, 2], Sr[k, 2], Sm[k, 1], Sr[k, 1], -1.0)
        pm, pr = gdot(bm, br, dm[None], dr[None])
        m_, r_ = scal(inv, pm, pr); Sm[k + 1, 1] = m_; Sr[k + 1, 1] = r_
        dm, dr = add(Sm[k, 0], Sr[k, 0], Sm[k, 2], Sr[k, 2], -1.0)
        pm, pr = gdot(cm, cr, dm[None], dr[None])
        m_, r_ = scal(inv, pm, pr); Sm[k + 1, 2] = m_; Sr[k + 1, 2] = r_
    return Ball(Sm, Sr)

# ===================================================================================================
# Part 3. Lohner integrator (C0 and C1) and the C1 Poincare map  (lohner.py)
# ===================================================================================================
"""C^0/C^1 Lohner-type Taylor integrator and Poincare map in numpy ball arithmetic.

Port (to ball.py arithmetic, numpy + mpmath only) of the algorithm of C. Hendrick's
code/hh_lohner.py (hh-dynamics, Apache License 2.0), which follows Zgliczynski's C^1 Lohner
algorithm (Found. Comput. Math. 2 (2002)):

  set:   x = xbar + C r0 + B r            (xbar exact, C and B exact float matrices)
  C^1:   V = Vbar + BV RV                 (encloses D phi_t(x0) for all x0 in the set)

One step of size h, Taylor order p:
  X = hull of the set; Taylor coefficients x_k(xbar) (thin) and x_k(X), A_k(X) = D x_k over X;
  a priori enclosure Y of phi([0,h], X): sum_{k<=p} x_k(X)[0,h]^k + [0,h^{p+1}] x_{p+1}(Y) in int Y;
  C^1 a priori enclosure YV of D phi_s, s in [0,h]: sum A_k(X)[0,h]^k + [0,h^{p+1}] A_{p+1}(Y) YV in int YV;
  phi_s(x0) in Phi(xbar, s) + x_{p+1}(Y) s^{p+1} + M(s)(x0 - xbar), M(s) = sum_k A_k(X) s^k;
  D phi_s(x0) in N(s) = M(s) + A_{p+1}(Y) YV s^{p+1};
  Lohner update with a column-pivoted QR frame (float QR only chooses the frame; its inverse is
  enclosed rigorously).
"""
import numpy as np




class EnclosureFailure(RuntimeError):
    pass


class PoincareFailure(RuntimeError):
    pass


def zero_to(x):
    """Ball containing [0, x] for a nonnegative float/ball upper value x."""
    hi = float(np.nextafter(x, np.inf)) if not isinstance(x, Ball) else float(x.hi())
    return Ball.from_interval(np.array(0.0), np.array(hi))


def bpow(s, k):
    out = Ball.exact(np.array(1.0))
    for _ in range(k):
        out = out * s
    return out


def horner(coeffs, s):
    """sum_k coeffs[k] s^k for a list of Balls (vectors or matrices) and a Ball scalar s."""
    P = coeffs[-1]
    for k in range(len(coeffs) - 2, -1, -1):
        P = P * s + coeffs[k]
    return P


def bmid(b):
    return b.m.copy()


def qr_frame(Amid, widths):
    w = np.where(widths > 0, widths, 0.0)
    norms = np.linalg.norm(Amid, axis=0) * w
    perm = np.argsort(-norms, kind='stable')
    Q, _ = np.linalg.qr(Amid[:, perm])
    return Q


class LSet:
    def __init__(self, t, xbar, C, r0, B, r, Vbar=None, BV=None, RV=None):
        self.t, self.xbar, self.C, self.r0, self.B, self.r = t, xbar, C, r0, B, r
        self.Vbar, self.BV, self.RV = Vbar, BV, RV

    @property
    def d(self):
        return self.xbar.m.shape[0]

    def hull(self):
        return self.xbar + bmatmul(Ball.exact(self.C), self.r0) + bmatmul(Ball.exact(self.B), self.r)

    def Vhull(self):
        return self.Vbar + bmatmul(Ball.exact(self.BV), self.RV)

    @staticmethod
    def from_box(center, C, r0, C1=True):
        d = len(center)
        xbar = Ball.exact(np.array(center, float))
        B = np.eye(d)
        r = Ball.exact(np.zeros(d))
        if C1:
            return LSet(Ball.exact(np.array(0.0)), xbar, np.array(C, float), r0, B, r,
                        Ball.exact(np.eye(d)), np.eye(d), Ball.exact(np.zeros((d, d))))
        return LSet(Ball.exact(np.array(0.0)), xbar, np.array(C, float), r0, B, r)


def _vec_list(S):
    """Ball (N+1, d, G) -> list of value Balls (d,)."""
    return [Ball(S.m[k, :, 0], S.r[k, :, 0]) for k in range(S.m.shape[0])]


def _mat_list(S):
    return [Ball(S.m[k, :, 1:], S.r[k, :, 1:]) for k in range(S.m.shape[0])]


class StepData:
    def __init__(self, S, p, xs_bar, A_X, rem, Y, h, AY=None, YV=None, fY=None):
        self.S, self.p, self.xs_bar, self.A_X = S, p, xs_bar, A_X
        self.rem, self.Y, self.h, self.AY, self.YV, self.fY = rem, Y, h, AY, YV, fY

    def M(self, s):
        return horner(self.A_X, s)

    def affine(self, s):
        a = horner(self.xs_bar, s) + self.rem * bpow(s, self.p + 1)
        M = self.M(s)
        return a, bmatmul(M, Ball.exact(self.S.C)), bmatmul(M, Ball.exact(self.S.B)), M

    def enclose(self, s):
        a, G0, G1, _ = self.affine(s)
        return a + bmatmul(G0, self.S.r0) + bmatmul(G1, self.S.r)

    def N(self, s, M=None):
        if M is None:
            M = self.M(s)
        return M + bmatmul(self.AY, self.YV) * bpow(s, self.p + 1)


class Integrator:
    def __init__(self, order=20, tol=1e-16, hmax=0.5, C1=True, tol_rem=1e-13, scale=None, frame_scale=None):
        self.p, self.tol, self.hmax, self.C1, self.tol_rem = order, tol, hmax, C1, tol_rem
        self.scale = scale
        # coordinate scales used only to choose the Lohner frames (B = diag(fs) Q with Q orthogonal
        # for the scaled matrix); any invertible B is valid since B^{-1} is enclosed rigorously
        self.fs = None if frame_scale is None else np.asarray(frame_scale, float)
        self.h_last = None
        self.stats = {'steps': 0, 'retries': 0, 'shrinks': 0}

    def _scale(self, i, val):
        return self.scale[i] if self.scale is not None else max(1.0, abs(val))

    def prepare(self, S):
        X = S.hull()
        xs_bar = _vec_list(series(S.xbar, self.p, grad=False))
        SX = series(X, self.p, grad=True)
        return {'X': X, 'xs_bar': xs_bar, 'xs_X': _vec_list(SX), 'A_X': _mat_list(SX)}

    def suggest_h(self, prep):
        xs = prep['xs_bar']; p = self.p
        h = self.hmax
        for i in range(xs[0].m.shape[0]):
            sc = self._scale(i, float(xs[0].m[i]))
            for k in (p - 1, p):
                c = abs(float(xs[k].m[i])) + float(xs[k].r[i])
                if c > 0:
                    h = min(h, (self.tol * sc / c) ** (1.0 / k))
        if self.h_last is not None:
            h = min(h, 1.5 * self.h_last)
        return 0.9 * h

    def enclose(self, S, prep, h):
        p = self.p; d = S.d
        hb = Ball.exact(np.array(h))
        I = [Ball.exact(np.array(1.0))]
        hk = Ball.exact(np.array(1.0))
        for k in range(1, p + 2):
            hk = hk * hb
            I.append(zero_to(hk))
        xs_X = prep['xs_X']
        Yb = xs_X[0]
        for k in range(1, p + 1):
            Yb = Yb + xs_X[k] * I[k]
        Y = Yb.inflate(0.05, 1e-14)
        ok = False
        for attempt in range(4):
            try:
                SY = series(Y, p + 1, grad=self.C1)
            except ZeroDivisionError:
                raise EnclosureFailure('division by zero in series over Y')
            xY = _vec_list(SY)
            cand = Yb + xY[p + 1] * I[p + 1]
            if np.all(np.isfinite(cand.m)) and np.all(np.isfinite(cand.r)) and Y.contains_interior(cand):
                ok = True
                break
            self.stats['retries'] += 1
            Y = Y.union(cand).inflate(1.0, 1e-12)
        if not ok:
            raise EnclosureFailure('a priori enclosure not verified')
        rem = xY[p + 1]
        fY = xY[1]
        AY = YV = None
        if self.C1:
            AY = _mat_list(SY)[p + 1]
            A_X = prep['A_X']
            YVb = A_X[0]
            for k in range(1, p + 1):
                YVb = YVb + A_X[k] * I[k]
            YV = YVb.inflate(0.05, 1e-14)
            ok = False
            for attempt in range(6):
                cand = YVb + bmatmul(AY, YV) * I[p + 1]
                if np.all(np.isfinite(cand.r)) and YV.contains_interior(cand):
                    ok = True
                    break
                self.stats['retries'] += 1
                YV = YV.union(cand).inflate(1.0, 1e-12)
            if not ok:
                raise EnclosureFailure('a priori enclosure of D phi not verified')
        return StepData(S, p, prep['xs_bar'], prep['A_X'], rem, Y, h, AY, YV, fY)

    def rem_worst(self, sd, prep, h):
        hp = bpow(Ball.exact(np.array(h)), self.p + 1)
        R = sd.rem * hp
        X = prep['X']
        worst = 0.0
        for i in range(sd.S.d):
            rr = abs(float(R.m[i])) + float(R.r[i])
            tol_i = max(self.tol_rem * self._scale(i, float(X.m[i])), 1e-3 * float(X.r[i]))
            if tol_i > 0:
                worst = max(worst, rr / tol_i)
        return worst

    def enclose_controlled(self, S, prep, h):
        for tries in range(14):
            try:
                sd = self.enclose(S, prep, h)
            except EnclosureFailure:
                h *= 0.5
                continue
            worst = self.rem_worst(sd, prep, h)
            if worst <= 1.0:
                self.h_last = h
                return sd, h
            self.stats['shrinks'] += 1
            h *= min(0.9, 0.95 * (1.0 / worst) ** (1.0 / (self.p + 1)))
        raise EnclosureFailure('step size control failed')

    def advance(self, sd, s):
        S = sd.S
        a, G0, G1, M = sd.affine(s)
        Mbar = M.m.copy()
        H = bmatmul(Ball.exact(S.C), S.r0) + bmatmul(Ball.exact(S.B), S.r)
        MC = bmatmul(Ball.exact(Mbar), Ball.exact(S.C))
        Cn = MC.m.copy()
        A = bmatmul(Ball.exact(Mbar), Ball.exact(S.B))
        Z = a + bmatmul(M - Ball.exact(Mbar), H) + bmatmul(MC - Ball.exact(Cn), S.r0)
        xbar_n = Ball.exact(Z.m.copy())
        z = Z - xbar_n
        widths = 2 * S.r.r + np.abs(S.r.m)
        if self.fs is None:
            Q = qr_frame(A.m, widths)
        else:
            Q = self.fs[:, None] * qr_frame(A.m / self.fs[:, None], widths)
        Binv = binv_point(Q)
        rn = bmatmul(bmatmul(Binv, A), S.r) + bmatmul(Binv, z)
        Vbar_n = BVn = RVn = None
        if self.C1:
            Nm = sd.N(s, M)
            Nbar = Ball.exact(Nm.m.copy())
            Vh = S.Vhull()
            ZV = bmatmul(Nbar, S.Vbar) + bmatmul(Nm - Nbar, Vh)
            Vbar_n = Ball.exact(ZV.m.copy())
            zV = ZV - Vbar_n
            AV = bmatmul(Nbar, Ball.exact(S.BV))
            wr = np.max(2 * S.RV.r + np.abs(S.RV.m), axis=1)
            if self.fs is None:
                QV = qr_frame(AV.m, wr)
            else:
                QV = self.fs[:, None] * qr_frame(AV.m / self.fs[:, None], wr)
            BVinv = binv_point(QV)
            RVn = bmatmul(bmatmul(BVinv, AV), S.RV) + bmatmul(BVinv, zV)
            BVn = QV
        return LSet(S.t + s, xbar_n, Cn, S.r0, Q, rn, Vbar_n, BVn, RVn)


def vfield(Y):
    """Extended vector field (value) over a Ball (d,)."""
    S = series(Y, 1, grad=False)
    return Ball(S.m[1, :, 0], S.r[1, :, 0])


def vfield_jac(Y):
    """Value and Jacobian of the extended vector field over a Ball."""
    S = series(Y, 1, grad=True)
    return Ball(S.m[1, :, 0], S.r[1, :, 0]), Ball(S.m[1, :, 1:], S.r[1, :, 1:])


def _poly_root(coeffs, c, h):
    pc = np.array(coeffs[::-1], dtype=float)
    pc[-1] -= c
    g = lambda s: np.polyval(pc, s)
    ss = np.linspace(0.0, h, 129)
    vals = g(ss)
    for i in range(128):
        if vals[i] < 0 <= vals[i + 1]:
            lo, hi = ss[i], ss[i + 1]
            for _ in range(200):
                mid = 0.5 * (lo + hi)
                if g(mid) < 0:
                    lo = mid
                else:
                    hi = mid
                if hi - lo <= 1e-17 * max(1.0, hi):
                    break
            return 0.5 * (lo + hi)
    return None


def _g_at(sd, idx, c, s, sg):
    Xs = sd.enclose(Ball.exact(np.array(s)))
    return (Xs[idx] - c) * sg


def _pos(b):
    return bool(np.all(b.m - b.r > 0) and np.all((b.m - b.r) * (1 - 4 * U) - ETA > 0))


def _neg(b):
    return _pos(-b)


def _crossing_window(sd, idx, c, sm, h, sg):
    fi = sd.fY[idx] * sg
    fi_lo = float(fi.m - fi.r)
    gm = _g_at(sd, idx, c, sm, sg)
    spread = abs(float(gm.m)) + float(gm.r)
    delta = 1.2 * spread / fi_lo + 1e-15 * max(1.0, sm)
    for _ in range(40):
        slo, shi = max(sm - delta, 0.0), sm + delta
        if shi >= h:
            return None
        ok_lo = (slo == 0.0) or _neg(_g_at(sd, idx, c, slo, sg))
        if ok_lo and _pos(_g_at(sd, idx, c, shi, sg)):
            return slo, shi
        delta *= 2.0
    return None


def _crossing(integ, sd, idx, c, sm, slo, shi, sg):
    """Enclosure of the hit point, hitting time and (C1) derivative of the hitting map, for all
    initial conditions of the set, given a time window [slo, shi] in which g = sg (y_idx - c) is
    negative at slo, positive at shi and strictly increasing on the a priori enclosure."""
    S = sd.S; d = S.d
    T = Ball.from_interval(np.array(slo), np.array(shi))
    YT = sd.enclose(T)
    fYT = vfield(YT)
    fu = fYT[idx]
    if not _pos(fu * sg):
        return None
    a, G0, G1, M = sd.affine(Ball.exact(np.array(sm)))
    # phi_t(x0) = a + G0 r0 + G1 r + O on t = sm; the hit point P = phi_tau(x0) satisfies, by the
    # mean value theorem in t, P = phi_sm(x0) + f(Y_T)(tau - sm) with tau - sm = -(phi_sm(x0)_idx - c)/f_idx
    Q = fYT / fu
    av = a - Q * (a[idx] - c)
    QB = Ball(Q.m[:, None] * np.ones((1, G0.m.shape[1])), Q.r[:, None] * np.ones((1, G0.m.shape[1])))
    G0i = Ball(np.ones((d, 1)) * G0.m[idx][None, :], np.ones((d, 1)) * G0.r[idx][None, :])
    PG0 = G0 - QB * G0i
    QB1 = Ball(Q.m[:, None] * np.ones((1, d)), Q.r[:, None] * np.ones((1, d)))
    G1i = Ball(np.ones((d, 1)) * G1.m[idx][None, :], np.ones((d, 1)) * G1.r[idx][None, :])
    PG1 = G1 - QB1 * G1i
    P = av + bmatmul(PG0, S.r0) + bmatmul(PG1, S.r)
    lo = np.maximum(P.lo(), YT.lo()); hi = np.minimum(P.hi(), YT.hi())
    if not np.all(lo <= hi):
        return None
    P = Ball.from_interval(lo, hi)
    P.m[idx] = c; P.r[idx] = 0.0
    uvar = (a[idx] - c) + bmatmul(G0, S.r0)[idx] + bmatmul(G1, S.r)[idx]
    tau = S.t + Ball.exact(np.array(sm)) - uvar / fu
    tlo = max(float(tau.lo()), float((S.t + T).lo())); thi = min(float(tau.hi()), float((S.t + T).hi()))
    tau = Ball.from_interval(np.array(tlo), np.array(thi))
    fP, DfP = vfield_jac(P)
    out = {'P': P, 'tau': tau, 'fP': fP, 'DfP': DfP}
    if integ.C1:
        NT = sd.N(T)
        Dphi = bmatmul(NT, S.Vbar) + bmatmul(bmatmul(NT, Ball.exact(S.BV)), S.RV)
        fpi = fP[idx]
        if not _pos(fpi * sg):
            return None
        e = np.zeros(d); e[idx] = 1.0
        F = Ball(np.outer(fP.m, e), np.outer(fP.r, e))
        Proj = Ball.exact(np.eye(d)) - F / fpi
        out['Dphi'] = Dphi
        out['DP'] = bmatmul(Proj, Dphi)
    return out


def poincare(integ, S, idx, c, sg=1.0, start=None, tmax=60.0, log=None, watch=None):
    """First hit of the section {sg (y_idx - c) = 0} in the direction sg y_idx' > 0.

    start = (c0, sg0): the initial set lies exactly on {y_idx = c0} and moves with sg0 y_idx' > 0
    (default: on the target section itself).  If the start lies on the target section, the hit
    is the first one after the set has left it (phase 'departing', certified by g > 0).
    watch = list of (c_w, sg_w) sections that must NOT be hit (in their direction) before the
    target hit; the check is done on every step's a priori enclosure."""
    if start is None:
        start = (c, sg)
    c0, sg0 = start
    if not (S.xbar.m[idx] == c0 and S.xbar.r[idx] == 0 and np.all(S.C[idx] == 0)
            and np.all(S.r.m == 0) and np.all(S.r.r == 0)):
        raise PoincareFailure('initial set not on the start section')
    same = (c0 == c and sg0 == sg)
    phase = 'departing' if same else 'free'
    if not same:
        g0 = (S.xbar[idx] - c) * sg
        if not (_neg(g0) or _pos(g0)):
            raise PoincareFailure('start on the target hyperplane')
    nsteps = 0; passes = 0
    first = True
    while True:
        if float(S.t.m) > tmax:
            raise PoincareFailure('no hit before tmax')
        prep = integ.prepare(S)
        Xs = prep['X']
        h = integ.suggest_h(prep)
        committed = False
        for attempt in range(14):
            sd, h = integ.enclose_controlled(S, prep, h)
            gY = (sd.Y[idx] - c) * sg
            gd = sd.fY[idx] * sg
            meets = not (_pos(gY) or _neg(gY))
            if watch:
                for (cw, sw) in watch:
                    gw = (sd.Y[idx] - cw) * sw
                    if not (_pos(gw) or _neg(gw) or _neg(sd.fY[idx] * sw)):
                        # allowed only on the first step when the watched section is the start
                        # section and y_idx moves strictly away from it on the whole step
                        if not (first and cw == c0 and sw == sg0 and _pos(sd.fY[idx] * sw)):
                            raise PoincareFailure('watched section possibly hit')
            if phase == 'departing':
                if not _pos(gd):
                    raise PoincareFailure('departure not transversal')
                S_new = integ.advance(sd, Ball.exact(np.array(h)))
                if _pos((S_new.hull()[idx] - c) * sg):
                    phase = 'free'
                committed = True
                break
            gX = (Xs[idx] - c) * sg
            if (not meets) or _neg(gd) or (_pos(gd) and _pos(gX)):
                S_new = integ.advance(sd, Ball.exact(np.array(h)))
                if meets and _neg(gd):
                    passes += 1
                committed = True
                break
            if _pos(gd):
                if not _neg(gX):
                    raise PoincareFailure('set straddles the section at the start of the hitting step')
                coeffs = [sg * float(v.m[idx]) for v in sd.xs_bar]
                sm = _poly_root(coeffs, sg * c, h)
                if sm is None:
                    S_new = integ.advance(sd, Ball.exact(np.array(h)))
                    if _neg((S_new.hull()[idx] - c) * sg):
                        committed = True
                        break
                    h *= 0.5
                    continue
                win = _crossing_window(sd, idx, c, sm, h, sg)
                if win is None:
                    # stop short of the crossing: g is increasing on the whole step (gd > 0 on Y),
                    # so a step that ends strictly below the section has not crossed it
                    h_app = 0.6 * sm
                    sd2 = integ.enclose(S, prep, h_app)
                    if not _pos(sd2.fY[idx] * sg):
                        raise PoincareFailure('ambiguous approach')
                    S_try = integ.advance(sd2, Ball.exact(np.array(h_app)))
                    if _neg((S_try.hull()[idx] - c) * sg):
                        sd, S_new, h = sd2, S_try, h_app
                        committed = True
                        break
                    raise PoincareFailure('approach failed')
                res = _crossing(integ, sd, idx, c, sm, win[0], win[1], sg)
                if res is None:
                    raise PoincareFailure('crossing enclosure failed')
                res.update(passes=passes, steps=nsteps + 1)
                return res
            h *= 0.5
        if not committed:
            raise PoincareFailure('could not resolve the section in a step')
        S = S_new
        first = False
        nsteps += 1
        integ.stats['steps'] += 1
        if log is not None and nsteps % 50 == 0:
            log('    step %d t=%.6f h=%.3e' % (nsteps, float(S.t.m), h))

# ===================================================================================================
# Part 4. Splitting affine sets  (split.py)
# ===================================================================================================
import numpy as np




def split_set(S, idx, n):
    """Split an affine set along the r0-parameter with the largest effect on coordinate idx."""
    contrib = np.abs(S.C[idx, :]) * (np.abs(S.r0.m) + S.r0.r)
    j = int(np.argmax(contrib))
    m, r = float(S.r0.m[j]), float(S.r0.r[j])
    out = []
    for k in range(n):
        a = m - r + 2 * r * k / n; b = m - r + 2 * r * (k + 1) / n
        cm = 0.5 * (a + b); cr = 0.5 * (b - a) * (1 + 1e-12) + 1e-300
        # shift: xbar + C[:,j]*cm  (as a Ball), r0_j -> ball(0, cr)
        shift = Ball.exact(S.C[:, j] * cm)
        xb = S.xbar + shift
        r0 = Ball(S.r0.m.copy(), S.r0.r.copy()); r0.m[j] = 0.0; r0.r[j] = cr
        # the rounding error of C[:,j]*cm is absorbed: exact product bound added to xbar radius
        xb = Ball(xb.m, xb.r + np.abs(S.C[:, j] * cm) * 2 ** -52 + 1e-300)
        out.append(LSet(S.t, xb, S.C, r0, S.B, S.r))
    return out


def g_spread(S, idx):
    return float(np.sum(np.abs(S.C[idx, :]) * (np.abs(S.r0.m) + S.r0.r)))


def split_until(S, idx, thr, maxpieces=64):
    """Split along the r0 parameters with the largest effect on coordinate idx until the affine spread
    of coordinate idx of every piece is below thr (or maxpieces is reached)."""
    pieces = [S]
    while len(pieces) < maxpieces:
        k = max(range(len(pieces)), key=lambda i: g_spread(pieces[i], idx))
        if g_spread(pieces[k], idx) <= thr:
            break
        P = pieces.pop(k)
        pieces.extend(split_set(P, idx, 2))
    return pieces

# ===================================================================================================
# Part 5. First crossings by projection along the field  (cross3.py)
# ===================================================================================================
"""First crossing of a target hyperplane {y_idx = c} in direction sg by every point of an affine
(Lohner) set, C^0, with the crossing enclosed by projection along the vector field.

g(q) = sg (q_idx - c).  States of the whole set: below (g < 0), above (g > 0, not crossed), down
(g' < 0 required at target points), up (crossing window: g' > 0 required on the whole step
enclosure).  The sign of g' outside the window is tested on the step enclosure with y_idx = c
(only target points matter for crossings).

Crossing: let W be the hull of the step enclosures of the window (from the first step whose
enclosure meets the target to the step after which the set is certainly past it).  Every point
crosses exactly once inside the window.  Let Q = phi(tau, S) at a time tau of the window.  For
q in Q with crossing time s (|s| within the window), the mean value theorem gives
   0 = g(phi(s, q)) = g(q) + s g'(xi),  phi(s, q) = q + s f(xi'),  xi, xi' in W,
so P(q) = q - g(q) w with w in f(W) / g'(W).  With wbar = mid(w):
   P(q) in T q + sg c wbar + |g(q)| rad(w),   T = I - sg wbar e_idx^T,
where T q is evaluated on the affine representation of Q and |g(q)| <= max |g| over hull(Q).
The idx-component of P(q) is exactly c."""
import numpy as np





class CrossFailure(RuntimeError):
    pass


def _gd_sec(Y, idx, c, sg):
    Ys = Ball(Y.m.copy(), Y.r.copy()); Ys.m[idx] = c; Ys.r[idx] = 0.0
    return vfield(Ys)[idx] * sg


def _up(x):
    return x * (1 + 8 * U) + ETA


def first_hit(integ, S, idx, c, sg, tmax=300.0, hmin=1e-7, maxsteps=6000, split_thr=None, state0=None, _depth=0):
    """Returns (Snew, lo, hi, tlo, thi, nsteps): Snew an affine set (t = 0) on the target containing
    every first-crossing point, [lo, hi] its hull, [tlo, thi] the crossing-time window."""
    H0 = (S.hull()[idx] - c) * sg
    if state0 is not None:
        state = state0
    elif (S.xbar.m[idx] == c and S.xbar.r[idx] == 0 and np.all(S.C[idx] == 0) and np.all(S.r.m == 0)
          and np.all(S.r.r == 0) and _pos(_gd_sec(S.hull(), idx, c, sg))):
        state = 'dep'
    elif _neg(H0):
        state = 'below'
    elif _pos(H0):
        state = 'above'
    else:
        if not _neg(_gd_sec(S.hull(), idx, c, sg)):
            raise CrossFailure('initial set meets the target without leaving it')
        state = 'down'
    nsteps = 0
    window = []
    while True:
        if float(S.t.m) > tmax or nsteps > maxsteps:
            raise CrossFailure('no hit before tmax (state %s, t=%.3f)' % (state, float(S.t.m)))
        prep = integ.prepare(S)
        h = integ.suggest_h(prep)
        while True:
            if h < hmin:
                raise CrossFailure('step size underflow in state %s at t=%.4f' % (state, float(S.t.m)))
            try:
                sd, h = integ.enclose_controlled(S, prep, h)
            except EnclosureFailure:
                raise CrossFailure('enclosure failed at t=%.4f' % float(S.t.m))
            g = (sd.Y[idx] - c) * sg
            meets = not (_pos(g) or _neg(g))
            gpos = gneg = gfull = False
            if meets:
                gd = _gd_sec(sd.Y, idx, c, sg)
                gpos, gneg = _pos(gd), _neg(gd)
                if gpos and state in ('below', 'up'):
                    gfull = _pos(vfield(sd.Y)[idx] * sg)
            if state == 'dep':
                ok = _pos(_gd_sec(sd.Y, idx, c, sg))
            elif state == 'up':
                ok = (not meets) or gfull
            elif state == 'down':
                ok = (not meets) or gneg
            elif state == 'below':
                ok = (not meets) or gneg or gfull
            else:
                ok = (not meets) or gpos or gneg
            if ok:
                break
            h *= 0.5
        S_new = integ.advance(sd, Ball.exact(np.array(h)))
        nsteps += 1
        Hn = (S_new.hull()[idx] - c) * sg
        if state == 'dep':
            if _pos(Hn):
                state = 'above'
        elif state == 'above':
            if meets and gneg:
                state = 'below' if _neg(Hn) else 'down'
        elif state == 'down':
            if _neg(Hn):
                state = 'below'
        elif state == 'below':
            if meets and gpos:
                state = 'up'
                if split_thr is not None and _depth < 6 and g_spread(S, idx) > split_thr:
                    # split the set (certainly below the target at this time) and run the pieces
                    res = [first_hit(integ, P, idx, c, sg, tmax, hmin, maxsteps, None, 'below', _depth + 1)
                           for P in split_until(S, idx, split_thr)]
                    lo = np.min([r[1] for r in res], axis=0); hi = np.max([r[2] for r in res], axis=0)
                    tlo = min(r[3] for r in res); thi = max(r[4] for r in res)
                    return None, lo, hi, tlo, thi, nsteps + sum(r[5] for r in res)
        if state == 'up':
            window.append((sd, h, S.t))
            if _pos(Hn):
                return _project(integ, window, idx, c, sg) + (nsteps,)
        S = S_new


def _project(integ, window, idx, c, sg):
    W = window[0][0].Y
    for sd, h, t0 in window[1:]:
        W = W.union(sd.Y)
    Gd = vfield(W)[idx] * sg
    if not _pos(Gd):
        raise CrossFailure('field not transversal on the crossing window')
    # time tau: where the centre trajectory crosses (any time of the window is valid)
    pick = None
    for j, (sd, h, t0) in enumerate(window):
        coeffs = [sg * float(v.m[idx]) for v in sd.xs_bar]
        s = _poly_root(coeffs, sg * c, h)
        if s is not None:
            pick = (j, s); break
    if pick is None:
        j = len(window) // 2
        pick = (j, 0.5 * window[j][1])
    j0, s0 = pick
    Q = integ.advance(window[j0][0], Ball.exact(np.array(s0)))
    tau = float(window[j0][2].m) + s0          # absolute time of Q (float; Q.t is its ball)
    G = (Q.hull()[idx] - c)
    Gmax = _up(max(abs(float(G.lo())), abs(float(G.hi()))))
    # every point q of Q crosses at tau + s(q), |s(q)| <= Gmax / min g' over the trajectory
    # segment between tau and the crossing (mean value theorem); both times lie in the window
    for it in range(2):
        gmin = float(Gd.lo())
        sig = _up(Gmax / gmin) if gmin > 0 else np.inf
        Wt = None
        for (sd, h, t0) in window:
            reference = Q.t - t0 + Ball(np.array(0.0), np.array(sig))
            outer_lo = max(0.0, float(reference.lo()))
            outer_hi = min(h, float(reference.hi()))
            a = float(t0.m); lo_t = max(0.0, tau - sig - a); hi_t = min(h, tau + sig - a)
            if lo_t > hi_t:
                assert outer_lo > outer_hi, (lo_t, hi_t, outer_lo, outer_hi)
                continue
            sI = Ball.from_interval(np.array(max(0.0, lo_t - 1e-12)), np.array(min(h, hi_t + 1e-12)))
            if outer_lo <= outer_hi:
                assert float(sI.lo()) <= outer_lo <= outer_hi <= float(sI.hi())
            E = sd.enclose(sI)
            Wt = E if Wt is None else Wt.union(E)
        if Wt is None:
            break
        W = Wt
        Gd2 = vfield(W)[idx] * sg
        if not _pos(Gd2):
            break
        Gd = Gd2
    F = vfield(W)
    Gd = F[idx] * sg
    if not _pos(Gd):
        raise CrossFailure('field not transversal near the crossing')
    d = Q.d
    w = F * Gd.recip()                       # Ball vector
    wbar = w.m.copy()
    T = np.eye(d)
    T[:, idx] -= sg * wbar                   # rows != idx are exact; row idx is overwritten below
    Tb = Ball.exact(T)
    xb = bmatmul(Tb, Q.xbar) + Ball.exact(sg * c * wbar)
    Cn = bmatmul(Tb, Ball.exact(Q.C))
    BR = bmatmul(bmatmul(Tb, Ball.exact(Q.B)), Q.r)
    r0abs = _up(np.abs(Q.r0.m) + Q.r0.r)
    center = xb.m + BR.m
    err = _up(xb.r + BR.r + _up(Cn.r @ r0abs) + _up(Gmax * _up(w.r)) + U * np.abs(center) * 4)
    center = center.copy(); center[idx] = c; err[idx] = 0.0
    Cm = Cn.m.copy(); Cm[idx, :] = 0.0
    free = [i for i in range(d) if i != idx]
    E = np.zeros((d, len(free)))
    for jj, i in enumerate(free):
        E[i, jj] = 1.0
    C_new = np.concatenate([Cm, E], axis=1)
    r0_new = Ball(np.concatenate([Q.r0.m, np.zeros(len(free))]), np.concatenate([Q.r0.r, err[free]]))
    Snew = LSet(Ball.exact(np.array(0.0)), Ball.exact(center), C_new, r0_new, np.eye(d), Ball.exact(np.zeros(d)))
    Hh = Snew.hull()
    tlo = float(window[0][2].lo()); thi = float((window[-1][2] + Ball.exact(np.array(window[-1][1]))).hi())
    return Snew, Hh.lo(), Hh.hi(), tlo, thi

# ===================================================================================================
# Part 6. Far region: the composite return map and box exclusion  (comp5.py)
# ===================================================================================================
"""Exclusion of fixed points of the composite map Sigma_x_up -> Sigma_y_up -> Sigma_z_down ->
Sigma_x_up, with adaptive splitting of the propagated affine sets inside the legs."""
import numpy as np






_bf = float(PAR['b'].m); _cf = float(PAR['c'].m)
M = (1 + _bf) * (1 + _cf) / (_bf * _cf) * (1 + 1e-12)
LNM = float(np.log(M)) + 1e-9
LEGS = [(1, 1.0, 1.0), (2, 1.0, -1.0), (0, 0.0, 1.0)]


def box_set(center, free, rad):
    d = len(center)
    C = np.zeros((d, len(free)))
    for j, i in enumerate(free):
        C[i, j] = 1.0
    return LSet.from_box(np.array(center, float), C, Ball(np.zeros(len(free)), np.array(rad, float)), C1=False)


PB = None    # parameter box (lo, hi) of floats for b and c (both), or None for the point PAR


def box_cover(y0, y1, z0, z1):
    """Affine set on {u = 0} containing the closed box [y0, y1] x [z0, z1] (float endpoints); with a
    parameter box PB, the state is (u, y, z, b, c) and the set also covers b, c in [PB[0], PB[1]]."""
    if PB is None:
        bm = Ball.from_interval(np.array([y0, z0]), np.array([y1, z1]))
        return box_set([0.0, float(bm.m[0]), float(bm.m[1])], [1, 2], [float(bm.r[0]), float(bm.r[1])])
    bm = Ball.from_interval(np.array([y0, z0, PB[0], PB[0]]), np.array([y1, z1, PB[1], PB[1]]))
    return box_set([0.0] + [float(v) for v in bm.m], [1, 2, 3, 4], [float(v) for v in bm.r])


def pattern_violated(leg, lo, hi):
    if leg == 0:   # at y_up: x > 1, z > 1 (and u <= ln M, z <= M)
        return hi[0] < 0 or lo[0] > LNM or hi[2] < 1.0 or lo[2] > M
    if leg == 1:   # at z_down: x < 1, y > 1 (y <= M)
        return lo[0] > 0 or hi[1] < 1.0 or lo[1] > M
    return lo[1] > 1.0 or lo[2] > 1.0   # at x_up: y < 1, z < 1


def excluded(integ, S, leg, B, depth, stats, maxdepth=4):
    """True if no point of S can be (the leg-image of) the x_up point of a periodic orbit lying in B."""
    idx, c, sg = LEGS[leg]
    try:
        S2, lo, hi, _, _, n = first_hit(integ, S, idx, c, sg)
        stats['steps'] += n
    except CrossFailure:
        stats['legfail'] += 1
        if depth >= maxdepth:
            return False
        return all(excluded(integ, P, leg, B, depth + 1, stats, maxdepth) for P in split_set(S, idx, 2))
    if pattern_violated(leg, lo, hi):
        return True
    if leg < 2:
        return excluded(integ, S2, leg + 1, B, depth, stats, maxdepth)
    y0, y1, z0, z1 = B
    if hi[1] < y0 or lo[1] > y1 or hi[2] < z0 or lo[2] > z1:
        return True
    if depth >= maxdepth:
        return False
    stats['refine'] += 1
    return all(excluded(integ, P, leg, B, depth + 1, stats, maxdepth) for P in split_set(S, idx, 2))


def box_excluded(integ, B, stats, maxdepth=4):
    S = box_cover(*B)
    return excluded(integ, S, 0, B, 0, stats, maxdepth)

# ===================================================================================================
# Part 7. Near E: blown-up coordinates  (near.py)
# ===================================================================================================
"""Near-E exclusion on Sigma_x_up in blown-up coordinates (v1, v2, v3, eps), (x,y,z) = E + eps v."""
import numpy as np






PBN = [None]   # parameter box (lo, hi) for b and c, or None


def arc_set(s0, s1, e0, e1):
    """Arc parameter s in [0,2]: s<=1: (v2, v3) = (-1, -s); s>=1: (v2, v3) = (-(2-s), -1). v1 = 0."""
    if s0 < 1.0 < s1:
        raise ValueError('arc piece must not contain s = 1 in its interior')
    bm = Ball.from_interval(np.array([s0, e0]), np.array([s1, e1]))   # covers [s0,s1] x [e0,e1]
    sm, sr = float(bm.m[0]), float(bm.r[0])
    em, er = float(bm.m[1]), float(bm.r[1])
    if s1 <= 1.0:
        c0 = [0.0, -1.0, -sm, em]; C = np.array([[0, 0], [0, 0], [-1.0, 0], [0, 1.0]])
    else:
        c0 = [0.0, -(2 - sm), -1.0, em]; C = np.array([[0, 0], [1.0, 0], [0, 0], [0, 1.0]])
    if PBN[0] is None:
        return LSet.from_box(np.array(c0), C, Ball(np.zeros(2), np.array([sr, er])), C1=False)
    pb = Ball.from_interval(np.array([PBN[0][0]]), np.array([PBN[0][1]]))
    Cp = np.zeros((6, 4)); Cp[:4, :2] = C; Cp[4, 2] = 1.0; Cp[5, 3] = 1.0
    c0 = c0 + [float(pb.m[0]), float(pb.m[0])]
    return LSet.from_box(np.array(c0), Cp, Ball(np.zeros(4), np.array([sr, er, float(pb.r[0]), float(pb.r[0])])), C1=False)


def arc_box(s0, s1):
    """(v2, v3) box of the arc piece."""
    if s1 <= 1.0:
        return (-1.0, -1.0, -s1, -s0)
    return (-(2 - s0), -(2 - s1), -1.0, -1.0)


def near_composite(integ, s0, s1, e0, e1, nsplit=1):
    S = arc_set(s0, s1, e0, e1)
    S, lo, hi, _, _, n1 = first_hit(integ, S, 1, 0.0, 1.0)      # y up: v2 = 0 upward
    if hi[0] < 0 or hi[2] < 0:                                  # pattern x>1, z>1
        return ('excluded', 1, None, None)
    S, lo, hi, _, _, n2 = first_hit(integ, S, 2, 0.0, -1.0)     # z down
    if lo[0] > 0 or hi[1] < 0:                                  # pattern x<1, y>1
        return ('excluded', 2, None, None)
    LO = HI = None
    for Sp in (split_set(S, 0, nsplit) if nsplit > 1 else [S]):
        _, lo, hi, _, _, n3 = first_hit(integ, Sp, 0, 0.0, 1.0)  # x up
        LO = lo if LO is None else np.minimum(LO, lo); HI = hi if HI is None else np.maximum(HI, hi)
    if LO[1] > 0 or LO[2] > 0:                                   # pattern y<1, z<1
        return ('excluded', 3, None, None)
    return ('image', LO, HI, (n1, n2, n3))


def arc_excluded(integ, s0, s1, e0, e1):
    try:
        r = near_composite(integ, s0, s1, e0, e1)
    except CrossFailure:
        return False
    if r[0] == 'excluded':
        return True
    lo, hi = r[1], r[2]
    b = arc_box(s0, s1)
    return bool(hi[1] < b[0] or lo[1] > b[1] or hi[2] < b[2] or lo[2] > b[3])

# Subdivision trees found offline (preorder; N = split, L = leaf to verify, S = box inside D or the corner)
FAR_TREE = {"0,0": "NNNLLNLLNNLLNLL", "0,1": "NNNLLNLLNNLLNLL", "0,2": "NNNLLNLLNNLLNLL", "0,3": "NNNLLNLLNNLLNLL", "0,4": "NNNLLLNNLLL", "0,5": "NNLLNLL", "0,6": "NNLLNLL", "0,7": "NNLLNLL", "1,0": "NNNNLNLLNLLNNNLLNLLNNLLNNLNLLNLLNNLLNLNLL", "1,1": "NNNNLLNNLLNNLLNLNNLLNLNLLNNLNLNLNLNNLNNLLNLLLNNNLLNLLNNNLLNNLNLLLNLLNNNLLNSNNNNLLLLLNNNLLLNNNNLNNNLLNLLLLLNNNNNNNLLLNLLLNNLLLLL", "1,2": "NNNLLNLLNNLLNLL", "1,3": "NNNLLLNNLLL", "1,4": "NNLLNLL", "1,5": "NNLLNLL", "1,6": "NNLLNLL", "1,7": "NNLLNLL", "2,0": "NNNLLNNLLLNNLLNLL", "2,1": "NNNNNLLNNLLLNLLNNNLLLNNLLLNNLLNNLLL", "2,2": "NNNLLNLLNNNLLNLLNLL", "2,3": "NNNLLLNNLLNLL", "2,4": "NNLLNLL", "2,5": "NNLLNLL", "2,6": "NNLLNLL", "2,7": "NNLLNLL", "3,0": "NNNLLNLLNNLLNLL", "3,1": "NNNLLNLLNNLLNLL", "3,2": "NNNLLNLLNNLLNLL", "3,3": "NNNLLNLLNNLLNLL", "3,4": "NNNLLLNNLLNLL", "3,5": "NNLLNLL", "3,6": "NNLLNLL", "3,7": "NNLLNLL", "4,0": "NNNLLNLLNNLLNLL", "4,1": "NNNLLNLLNNLLNLL", "4,2": "NNNLLNLLNNLLNLL", "4,3": "NNNLLNLLNNLLNLL", "4,4": "NNNLLNLLNNLLNLL", "4,5": "NNNLLNLLNNLLNLL", "4,6": "NNNLLNLLNLL", "4,7": "NNLLNNLLNLL", "5,0": "NNNLLNLLNNLLNLL", "5,1": "NNNLLNLLNNLLNLL", "5,2": "NNNLLNLLNNLLNLL", "5,3": "NNNLLNLLNNLLNLL", "5,4": "NNNLLNLLNNLLNLL", "5,5": "NNNLLNLLNNLLNLL", "5,6": "NNNLLNLNLLNNLLNLL", "5,7": "NNNLLNLLNNLLNLL", "6,0": "NNNNLLNLLNNLLNLLL", "6,1": "NNNNLLNLLNNLLNLLL", "6,2": "NNNNLLNLLNNLLNLLL", "6,3": "NNNNLLNLLNNLLNLLL", "6,4": "NNNNLLNLLNNLLNLLNLL", "6,5": "NNNNLLNNLLNLLNNNLLNLLNNLLNLLNLL", "6,6": "NNNNNLLNLLNNLNLLNLNLLNNLLNNLLNLLNNLLS", "6,7": "NNNNLNLLNLNLLNNNLLNLNLLNNLLNNLLNLLS", "7,0": "NNNLLNLLNNLLNLL", "7,1": "NNNLLNLLNNLLNLL", "7,2": "NNNLLNLLNNLNLLNLNLL", "7,3": "NNNLLNLNLLNNNLLNLNLLNNLNLLNNLLNLL", "7,4": "NNNNLLNLLNNLLNNLLNLLNNNNLLLNNLLNLLNNNLLNLLNNLLNLL", "7,5": "NNNNLNLLNNLLNLLNNNLLNLLNNLLNLLNNNNLLNLLNNLLLNNNLLLNNLNLNLLL", "7,6": "NNNNNLLNLLNLNLNLLNNNNLLNNLLNLLNNLNLLNLNLLNNLNNLLNLLNNLNLLNNLLNLLS", "7,7": "S"}
NEAR_TREE = {"0,0": "L", "0,1": "L", "0,10": "L", "0,11": "L", "0,12": "L", "0,13": "L", "0,14": "L", "0,15": "L", "0,16": "L", "0,17": "L", "0,18": "L", "0,19": "L", "0,2": "L", "0,20": "L", "0,21": "L", "0,22": "L", "0,23": "L", "0,24": "L", "0,25": "L", "0,26": "L", "0,27": "L", "0,28": "L", "0,29": "L", "0,3": "L", "0,30": "L", "0,31": "L", "0,32": "L", "0,33": "L", "0,34": "L", "0,35": "L", "0,36": "L", "0,37": "L", "0,38": "L", "0,39": "L", "0,4": "L", "0,40": "L", "0,41": "L", "0,42": "L", "0,43": "L", "0,44": "L", "0,45": "L", "0,46": "L", "0,47": "L", "0,48": "L", "0,49": "L", "0,5": "L", "0,6": "L", "0,7": "L", "0,8": "L", "0,9": "L", "1,0": "L", "1,1": "L", "1,10": "L", "1,11": "L", "1,12": "L", "1,13": "L", "1,14": "L", "1,15": "L", "1,16": "L", "1,17": "L", "1,18": "L", "1,19": "L", "1,2": "L", "1,20": "L", "1,21": "L", "1,22": "L", "1,23": "L", "1,24": "L", "1,25": "L", "1,26": "L", "1,27": "L", "1,28": "L", "1,29": "L", "1,3": "L", "1,30": "L", "1,31": "L", "1,32": "L", "1,33": "L", "1,34": "L", "1,35": "L", "1,36": "L", "1,37": "L", "1,38": "L", "1,39": "L", "1,4": "L", "1,40": "L", "1,41": "L", "1,42": "L", "1,43": "L", "1,44": "L", "1,45": "L", "1,46": "L", "1,47": "L", "1,48": "L", "1,49": "L", "1,5": "L", "1,6": "L", "1,7": "L", "1,8": "L", "1,9": "L", "2,0": "L", "2,1": "L", "2,10": "L", "2,11": "L", "2,12": "L", "2,13": "L", "2,14": "L", "2,15": "L", "2,16": "L", "2,17": "L", "2,18": "L", "2,19": "L", "2,2": "L", "2,20": "L", "2,21": "L", "2,22": "L", "2,23": "L", "2,24": "L", "2,25": "L", "2,26": "L", "2,27": "L", "2,28": "L", "2,29": "L", "2,3": "L", "2,30": "L", "2,31": "L", "2,32": "L", "2,33": "L", "2,34": "L", "2,35": "L", "2,36": "L", "2,37": "L", "2,38": "L", "2,39": "L", "2,4": "L", "2,40": "L", "2,41": "L", "2,42": "L", "2,43": "L", "2,44": "L", "2,45": "L", "2,46": "L", "2,47": "L", "2,48": "L", "2,49": "L", "2,5": "L", "2,6": "L", "2,7": "L", "2,8": "L", "2,9": "L", "3,0": "L", "3,1": "L", "3,10": "L", "3,11": "L", "3,12": "L", "3,13": "L", "3,14": "L", "3,15": "L", "3,16": "L", "3,17": "L", "3,18": "L", "3,19": "L", "3,2": "L", "3,20": "L", "3,21": "L", "3,22": "L", "3,23": "L", "3,24": "L", "3,25": "L", "3,26": "L", "3,27": "L", "3,28": "L", "3,29": "L", "3,3": "L", "3,30": "L", "3,31": "L", "3,32": "L", "3,33": "L", "3,34": "L", "3,35": "L", "3,36": "L", "3,37": "L", "3,38": "L", "3,39": "L", "3,4": "L", "3,40": "L", "3,41": "L", "3,42": "L", "3,43": "L", "3,44": "L", "3,45": "L", "3,46": "L", "3,47": "L", "3,48": "L", "3,49": "L", "3,5": "L", "3,6": "L", "3,7": "L", "3,8": "L", "3,9": "L"}

# =====================================================================================================
# Part 8. The certificate for b = c = 2/5.
# =====================================================================================================
import json, sys, time, warnings
from fractions import Fraction

np.seterr(all='ignore'); warnings.filterwarnings('ignore')
T0 = time.time()


def log(*a):
    print(*a, file=sys.stderr, flush=True)


# ---- constants and their exact checks --------------------------------------------------------------
# Parameter box: b and c each range independently over [P_LO, P_HI].  b and c are state variables of the
# integrated systems (b' = c' = 0), so every enclosure below holds for each (b, c) in the box.
P_LO = Fraction(999, 2500); P_HI = Fraction(1001, 2500)
PB_F = (float(np.nextafter(float(P_LO), -1.0)), float(np.nextafter(float(P_HI), 2.0)))   # outward floats
assert Fraction(PB_F[0]) <= P_LO and Fraction(PB_F[1]) >= P_HI
PB = PB_F; PBN[0] = PB_F
# the a priori constants are monotone in (b, c); take the worst corner b = c = P_LO
SIGMA_STAR = P_LO * P_LO / ((1 + P_LO) * (1 + P_LO))     # y/x > sigma*(b,c) >= SIGMA_STAR
RHO_STAR = P_LO / (1 + P_LO)                             # z/x > rho*(c) >= RHO_STAR
M_EXACT = 1 / SIGMA_STAR                                 # x, y, z < 1/sigma*(b,c) <= M_EXACT
M = 12.28; LNM = float(np.log(M)) + 1e-9               # used by the leg clips (checked below)
SIG = 0.0815                     # lower y-edge of the region Q on Sigma_x_up (<= SIGMA_STAR)
RHO = 0.2855                     # lower z-edge (<= RHO_STAR)
E0 = 0.125                       # corner {1 - E0 <= y, z <= 1} is handled in blown-up coordinates
P_STAR = (0.2854912920463335, 0.39114729059396225)     # approximate fixed point (y, z) on Sigma_x_up
RD = 0.003
K = (P_STAR[0] - RD, P_STAR[0] + RD, P_STAR[1] - RD, P_STAR[1] + RD)   # contraction box D
CE = (1.0 - E0, 1.0, 1.0 - E0, 1.0)
NC = 8
NARC = 50
SHELLS = [0.0, 0.03125, 0.0625, 0.09375, 0.125]


def check_constants():
    assert P_HI + P_LO == Fraction(4, 5) and P_LO + P_LO + 1 > 0 and 2 * P_HI < 1   # b + c < 1 on the box
    assert Fraction(SIG) <= SIGMA_STAR and Fraction(RHO) <= RHO_STAR
    assert Fraction(M) >= M_EXACT
    mpmath.mp.prec = 200
    a = Fraction(LNM)
    assert a > 0
    assert sum(a**i / math.factorial(i) for i in range(31)) > M_EXACT
    mpmath.mp.prec = 53
    assert Fraction(E0) == Fraction(1, 8) and SHELLS[-1] == E0 and SHELLS[0] == 0.0
    assert all(SHELLS[i] < SHELLS[i + 1] for i in range(len(SHELLS) - 1))
    # D lies strictly inside Q minus the corner
    assert SIG < K[0] and K[1] < CE[0] and RHO < K[2] and K[3] < CE[2]


def inside(b, R):
    return b[0] >= R[0] and b[1] <= R[1] and b[2] >= R[2] and b[3] <= R[3]


def disjoint(b, R):
    return b[1] <= R[0] or b[0] >= R[1] or b[3] <= R[2] or b[2] >= R[3]


def far_split(b):
    y0, y1, z0, z1 = b
    nearK = not (y1 < K[0] - 0.02 or y0 > K[1] + 0.02 or z1 < K[2] - 0.02 or z0 > K[3] + 0.02)
    for cut in ((K[0], K[1], 1 - E0) if nearK else (1 - E0,)):
        if y0 < cut < y1:
            return (y0, cut, z0, z1), (cut, y1, z0, z1)
    for cut in ((K[2], K[3], 1 - E0) if nearK else (1 - E0,)):
        if z0 < cut < z1:
            return (y0, y1, z0, cut), (y0, y1, cut, z1)
    if y1 - y0 >= z1 - z0:
        m = 0.5 * (y0 + y1); return (y0, m, z0, z1), (m, y1, z0, z1)
    m = 0.5 * (z0 + z1); return (y0, y1, z0, m), (y0, y1, m, z1)


def near_split(a, depth):
    s0, s1, e0, e1 = a
    if depth % 2 == 0:
        m = 0.5 * (s0 + s1); return (s0, m, e0, e1), (m, s1, e0, e1)
    m = 0.5 * (e0 + e1); return (s0, s1, e0, m), (s0, s1, m, e1)


STATS = {'far_leaves': 0, 'near_leaves': 0, 'skipped_corner': 0, 'skipped_D': 0, 'fallback': 0}


class CertificateFailure(RuntimeError):
    pass


def far_fallback(integ, b, depth):
    """Leaf of the recorded tree that does not verify on this machine: subdivide further."""
    STATS['fallback'] += 1
    if inside(b, CE) or inside(b, K):
        return
    if disjoint(b, K) and disjoint(b, CE) and box_excluded(integ, b, {'steps': 0, 'legfail': 0, 'refine': 0}, 2):
        STATS['far_leaves'] += 1
        return
    if depth > 8:
        raise CertificateFailure('far box %r not excluded' % (b,))
    for c in far_split(b):
        far_fallback(integ, c, depth + 1)


def far_replay(integ, b, code, pos):
    ch = code[pos]; pos += 1
    if ch == 'S':
        if inside(b, CE):
            STATS['skipped_corner'] += 1
        elif inside(b, K):
            STATS['skipped_D'] += 1
        else:
            far_fallback(integ, b, 0)
        return pos
    if ch == 'L':
        if not (disjoint(b, K) and disjoint(b, CE)):
            far_fallback(integ, b, 0)
            return pos
        if box_excluded(integ, b, {'steps': 0, 'legfail': 0, 'refine': 0}, 2):
            STATS['far_leaves'] += 1
        else:
            for c in far_split(b):
                far_fallback(integ, c, 1)
        return pos
    if ch == 'N':
        c1, c2 = far_split(b)
        pos = far_replay(integ, c1, code, pos)
        return far_replay(integ, c2, code, pos)
    raise CertificateFailure('bad tree code')


def near_fallback(integ, a, depth):
    STATS['fallback'] += 1
    if arc_excluded(integ, *a):
        STATS['near_leaves'] += 1
        return
    if depth > 8:
        raise CertificateFailure('near arc %r not excluded' % (a,))
    for c in near_split(a, depth):
        near_fallback(integ, c, depth + 1)


def near_replay(integ, a, code, pos, depth):
    ch = code[pos]; pos += 1
    if ch == 'L':
        if arc_excluded(integ, *a):
            STATS['near_leaves'] += 1
        else:
            for c in near_split(a, depth):
                near_fallback(integ, c, depth + 1)
        return pos
    if ch == 'N':
        c1, c2 = near_split(a, depth)
        pos = near_replay(integ, c1, code, pos, depth + 1)
        return near_replay(integ, c2, code, pos, depth + 1)
    raise CertificateFailure('bad tree code')


def contraction(n=4):
    """P maps D into its interior and |DP|_inf <= q < 1 on D: P has exactly one fixed point in D."""
    integC = Integrator(order=14, tol=1e-14, hmax=0.6, C1=True, tol_rem=1e-12)
    ye = [K[0] + (K[1] - K[0]) * k / n for k in range(n + 1)]; ye[0] = K[0]; ye[n] = K[1]
    ze = [K[2] + (K[3] - K[2]) * k / n for k in range(n + 1)]; ze[0] = K[2]; ze[n] = K[3]
    lo = np.array([np.inf, np.inf]); hi = -lo; q = 0.0; tlo = np.inf; thi = 0.0
    Cm = np.zeros((5, 4)); Cm[1, 0] = Cm[2, 1] = Cm[3, 2] = Cm[4, 3] = 1.0
    for i in range(n):
        for j in range(n):
            bm = Ball.from_interval(np.array([ye[i], ze[j], PB[0], PB[0]]), np.array([ye[i + 1], ze[j + 1], PB[1], PB[1]]))
            S = LSet.from_box(np.array([0.0, bm.m[0], bm.m[1], bm.m[2], bm.m[3]]), Cm, Ball(np.zeros(4), bm.r.copy()), C1=True)
            res = poincare(integC, S, 0, 0.0, sg=1.0, tmax=100)
            P = res['P']; DP = res['DP']
            lo = np.minimum(lo, P.lo()[1:3]); hi = np.maximum(hi, P.hi()[1:3])
            # derivative of (y, z) -> P(y, z; b, c) at fixed (b, c): the (y, z) block of DP
            A = (np.abs(DP.m[1:3, 1:3]) + DP.r[1:3, 1:3]) * (1 + 8 * U)
            q = max(q, float(np.max(A.sum(axis=1) * (1 + 8 * U))))
    inside_D = bool(lo[0] > K[0] and hi[0] < K[1] and lo[1] > K[2] and hi[1] < K[3])
    return inside_D, q, lo, hi, (tlo, thi)


def main():
    check_constants()
    log('constants checked: sigma* = %s, rho* = %s, M = %s' % (SIGMA_STAR, RHO_STAR, M_EXACT))
    # (b) contraction region D
    inside_D, q, lo, hi, Tw = contraction(n=5)
    log('D = [%.6f, %.6f] x [%.6f, %.6f]: P(D) in [%.6f, %.6f] x [%.6f, %.6f], inside: %s, |DP| <= %.4f, %.0fs'
        % (K[0], K[1], K[2], K[3], lo[0], hi[0], lo[1], hi[1], inside_D, q, time.time() - T0))
    if not (inside_D and q < 1):
        raise CertificateFailure('contraction test failed')
    integ = Integrator(order=12, tol=1e-12, hmax=0.8, C1=False, tol_rem=1e-10)
    # (a) the corner near E, in blown-up coordinates
    for k in range(len(SHELLS) - 1):
        for i in range(NARC):
            a = (2.0 * i / NARC, 2.0 * (i + 1) / NARC, SHELLS[k], SHELLS[k + 1])
            code = NEAR_TREE['%d,%d' % (k, i)]
            if near_replay(integ, a, code, 0, 0) != len(code):
                raise CertificateFailure('tree length')
        log('near-E shell eps in [%g, %g] excluded; %s, %.0fs' % (SHELLS[k], SHELLS[k + 1], STATS, time.time() - T0))
    # (c) the rest of Q
    ys = np.linspace(SIG, 1.0, NC + 1); zs = np.linspace(RHO, 1.0, NC + 1)
    assert ys[0] == SIG and ys[-1] == 1.0 and zs[0] == RHO and zs[-1] == 1.0
    for i in range(NC):
        for j in range(NC):
            b = (float(ys[i]), float(ys[i + 1]), float(zs[j]), float(zs[j + 1]))
            code = FAR_TREE['%d,%d' % (i, j)]
            if far_replay(integ, b, code, 0) != len(code):
                raise CertificateFailure('tree length')
        log('far row %d done; %s, %.0fs' % (i, STATS, time.time() - T0))
    log('all of Q outside D excluded; the periodic orbit is unique.  %s, total %.0fs' % (STATS, time.time() - T0))
    print(json.dumps({'interval': ['1', '1']}))


main()
