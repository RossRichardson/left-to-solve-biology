# Exactly three steady states in a mixed-sign subfamily

For every integer $m\ge 2$ and $q,d\ge 1$, the maximum over positive rates of
the number of positive steady states of Feliu–Helmer network (30) with
$a=(m,q)$ and $b=(m+d,0)$ is three. The interval `["3","3"]` refers to this
subfamily. The argument also applies after exchanging species or swapping
the two complexes.

## Reduction

Write $x,y$ for the concentrations and $u=\ell_1x^m y^q-\ell_2x^{m+d}$.
The steady state equations give $c_1x=du+\kappa_1$ and
$c_2y=-qu+\kappa_2$. Set $k_1=\kappa_1/d$, $k_2=\kappa_2/q$,
$L=k_1+k_2$, and $t=(u+k_1)/L$. Then $x=(dL/c_1)t$ and
$y=(qL/c_2)(1-t)$. The positive steady states correspond bijectively to the
zeros on $0<t<1$ of
```
P(t) = A t^m (1-t)^q - B t^(m+d) + K - t,
```
where $A=\ell_1(dL/c_1)^m(qL/c_2)^q/L>0$,
$B=\ell_2(dL/c_1)^{m+d}/L>0$, and $K=k_1/L\in(0,1)$.
Every such triple is possible. Take $c_1=d$, $c_2=q$, $\kappa_1=dK$,
$\kappa_2=q(1-K)$, $\ell_1=A$, and $\ell_2=B$.

## Upper bound

Let $D=m+q$ and $r=m+d$. Make the bijective substitution
$t=z/(1+z)$, $z>0$. When $r\le D$, clearing the denominator gives
```
(1+z)^D P(z/(1+z))
    = (K+(K-1)z)(1+z)^(D-1) + A z^m - B z^r (1+z)^(D-r).
```
With the $j$th coefficient divided by the positive $\binom Dj$, the baseline
sequence before adding the single positive coefficient at $j=m$ is
```
K - j/D - B binom(j,r)/binom(D,r),    j = 0,...,D.
```
This uses $\binom jr=0$ for $j<r$. The binomial ratio follows by canceling
factorials in $\binom{D-r}{j-r}/\binom Dj$. The baseline is strictly decreasing
because $j/D$ increases and $\binom jr$ is nondecreasing. Its nonzero signs
therefore change at most once. Changing a single coefficient can add at most
two sign changes, even when zero coefficients are dropped. Descartes' rule
bounds the positive roots, counted with multiplicity, by three.

When $r>D$, first omit the term with coefficient $-B$ and clear the degree
$D$ denominator. The remaining polynomial has the same baseline argument
with $B=0$, so it has at most three coefficient sign changes. Multiplying
it by $(1+z)^{r-D}$ cannot increase sign variation. To see this for one
factor, every nonzero coefficient after multiplication has the sign of
at least one of its two adjacent input coefficients. Choose such an input
index for every nonzero output coefficient in increasing order. The chosen
indices are nondecreasing, so their signs cannot have more changes than the
original sequence. The leading coefficient after multiplication is still
$K-1<0$. Restoring the omitted term subtracts $B$ from that leading
coefficient and leaves its sign unchanged. Descartes therefore applies for
$r>D$ as well.

## Attainment

For every allowed $m,q,d$, set $A=2^{D+1}$, $B=1$, $s=1/(4A)$ and $K=s/2$.
In the order $0,s,1/2,1$ the signs of $P$ are $+,-,+,-$. In fact $P(0)=K$,
$P(s)\le A s^2+K-s=-s/4$, $P(1/2)=2-2^{-r}+K-1/2>0$, and $P(1)=K-2$.
Continuity gives a root in each disjoint open interval. The upper bound
counting multiplicities gives exactly one simple root in each interval.

## Replay and scope

The parametric argument above proves the infinite-family claim. The Python
replay uses exact integers and rational numbers to check the transformed
coefficient identity, sign-variation bound and explicit attaining intervals
on a grid of exponent triples, plus two larger triples. It uses no numerical
root solver and incurs no rounding error.

[Feliu and Helmer, Section 4](https://arxiv.org/pdf/1807.02991) give selected
small mixed-sign exponent pairs by CAD, including $(m,q,d)=(2,1,1)$ and
$(3,1,1)$. Their Proposition 4.6 gives $\max(q,d)+2$ on its positive-flux interval
for this family. The bound here covers the entire positive steady-state
domain and arbitrary positive $q,d$.
