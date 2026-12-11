# A sharp upper bound of three for Feliu–Helmer network (30)

For every dimension and every pair of nonnegative integer exponent vectors
\(a,b\) with \(a_i\ne b_i\), the fully open model with one reversible
non-flow reaction has at most **three distinct positive steady states**.
Three is attained with positive rational parameters. This is the upper
bound in [Feliu and Helmer, Conjecture 4.1](https://arxiv.org/pdf/1807.02991).
The argument below supplies the proof. The replay checks derivative
identities and explicit witnesses with exact rational arithmetic.

## Signed flux

Write \(d_i=b_i-a_i\), \(I_+=\{i:d_i>0\}\), \(I_-=\{i:d_i<0\}\), and
\(u=\ell_1x^a-\ell_2x^b\). The steady-state equations give
\[
x_i(u)=\frac{|d_i|}{c_i}(k_i+\operatorname{sgn}(d_i)u),
\qquad k_i=\frac{\kappa_i}{|d_i|}>0.
\]
The domain \(J\) where all these coordinates are positive is an open
interval containing zero. Define \(P(u)=\ell_1x(u)^a>0\) and
\(R(u)=\ell_2x(u)^b/P(u)>0\). Positive steady states correspond
bijectively to roots of \(P(u)(1-R(u))-u\) in \(J\).

A positive constant \(C\) absorbs the rate factors in
\[
R(u)=C\prod_{i\in I_+}(k_i+u)^{d_i}
       \prod_{i\in I_-}(k_i-u)^{-|d_i|}.
\]
Every factor is positive and has nonnegative first, second, and third
derivatives on \(J\). At least one factor has strictly positive first
derivative, so \(R'>0\), \(R''\ge0\), and \(R'''\ge0\).

If \(R(0)=1\), the residual is positive for \(u<0\) and negative for
\(u>0\), so there is exactly one root, at zero. If \(R(0)>1\), exchange
the two complexes and their rate constants. This replaces \(u\) by
\(-u\) and the ratio by \(1/R(-u)\). It therefore suffices to consider
\(R(0)<1\). All roots then have \(u>0\) and \(R(u)<1\), which defines
an interval by monotonicity.

## Bound on the number of roots

On \(u>0,\ R(u)<1\), the steady-state equation is
\[
F(u)=\frac{P(u)(1-R(u))}{u}=1.
\]
Put \(V=R'/(1-R)\). The scaled logarithmic derivative is
\[
h(u)=u(\log F)'(u)=
 \sum_{i\in I_+}a_i\frac{u}{k_i+u}
 -\sum_{i\in I_-}a_i\frac{u}{k_i-u}
 -uV(u)-1.
\]
The first fractions are concave, with second derivatives
\(-2k_i/(k_i+u)^3\). The second fractions are convex, with second
derivatives \(2k_i/(k_i-u)^3\). Let \(S=1-R>0\). Then
\[
V'=\frac{R''}{S}+\frac{(R')^2}{S^2}>0,
\qquad
V''=\frac{R'''}{S}+\frac{3R'R''}{S^2}+\frac{2(R')^3}{S^3}>0.
\]
Consequently \((uV)''=2V'+uV''>0\). All other contributions to \(h''\)
are nonpositive, so \(h''<0\). By Rolle's theorem, \(h\) has at most two
distinct zeros. Four distinct roots of \(F=1\) would give at least three
distinct zeros of \((\log F)'\), and thus of \(h\). This proves the bound.

## Sharp maximum for each exponent pair

Set \(m=\sum_{i\in I_+}a_i\) and \(r=\sum_{i\in I_-}b_i\).
If \(m,r\le1\), then in either orientation the positive sum in \(h\)
is at most one, since each fraction \(u/(k_i+u)\) is below one.
Thus \(h<0\), so there is at most one root. For \(R(0)<1\), the residual
is positive at zero and becomes negative as \(R\) grows beyond one.
Indeed \(R\to\infty\) at the right endpoint of \(J\). A decreasing
coordinate tends to zero when this endpoint is finite. When it is
infinite, every coordinate increases and a positive power diverges.
The case \(R(0)=1\) was handled above.

If \(m\ge2\), take \(c_i=|d_i|\) and \(k_i=K\) for every increasing
coordinate. When decreasing coordinates are present, set \(k_i=1-K\)
for each. With \(t=u+K\), the residual becomes
\[
A t^m(1-t)^q-Bt^p(1-t)^r+K-t
\]
on \((0,1)\), where \(p=\sum_{I_+}b_i>m\), \(q=\sum_{I_-}a_i>r\),
\(A=\ell_1\), and \(B=\ell_2\). Take \(A=2^{m+q+1}\), \(B=1\),
\(s=1/(4A)\), and \(K=s/2\). The values at \(0,s,1/2,1\) have signs
\(+,-,+,-\). At \(s\) the value is at most \(As^2+K-s=-s/4\).
At \(1/2\) the first term equals two. If no coordinate decreases,
take \(q=r=0\). The first three signs are identical and \(t=A+1\)
gives the final negative sign because \(p>m\). The three disjoint
brackets and the upper bound give exactly three distinct roots.
When \(r\ge2\) instead, exchange the complexes. These parameters
are rational. The one-variable pair \(a=2,b=3\), for example,
has \((\ell_1,\ell_2,c_1,\kappa_1)=(6,1,11,6)\) with roots \(1,2,3\).

## Replay

The checker evaluates the monomial ratio and the first three derivatives
by exact power-series arithmetic. It independently checks the displayed
logarithmic derivative and concavity decomposition at rational points in
mixed-sign and one-sign domains, including reflection. It verifies
explicit three-root brackets in several dimensions. The finite checks test
the identities and witnesses. The inequalities above give the universal
conclusion.

Developed from desk candidate #1018 through parallel analysis of the
two-variable case and independent audit of the general concavity proof.
