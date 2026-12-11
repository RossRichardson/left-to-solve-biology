# Uniqueness near an interior Hopf segment

Consider the real differential equations

$$
x'=x(1-y),\qquad y'=b(z-y),\qquad z'=c(x-z),\qquad b,c>0 .
$$

**Proposition.** For every compact $K\subset(0,1)$ there is $\delta_K>0$ such that, whenever $b/(b+c)\in K$ and $0<1-b-c<\delta_K$, the positive orthant contains exactly one nonconstant periodic orbit, up to phase. It is hyperbolically attracting. The proof gives existence of the width $\delta_K$. An explicit rational value for this width remains to be certified.

The same proposition holds for real periodic solutions of the third-order equation

$$
u'''+(b+c)u''+bc\,u'+bc(e^u-1)=0 .
$$

Indeed $x=e^u$, $y=1-u'$ and $z=y-u''/b$ give inverse coordinates on solutions. On any periodic solution, $z$ equals $x>0$ at a minimum of $z$, and $y$ equals $z>0$ at a minimum of $y$.

## A common compact set for all cycles

Write $\rho=z/x$ and $\sigma=y/x$. Then $\rho'=c-(1+c)\rho+y\rho$ and $\sigma'=b\rho-(1+b)\sigma+y\sigma$. At their minima these give $\rho>c/(1+c)$ and $\sigma>bc/[(1+b)(1+c)]$. At a maximum of $x$ one has $y=1$. The extrema of $z$ and $y$ satisfy $z=x$ and $y=z$, respectively. Consequently all three coordinates are at most $M=(1+b)(1+c)/(bc)$. This is the ratio argument used in the existing parameter-box study. [PR 126 analysis](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126)

For a lower bound set $W=\log x-y/b-z/c$. The equations give $W'=1-x$. Thus $x=1$ at a minimum of the periodic function $W$, and $W\ge -M(1/b+1/c)$. Since $\log x\ge W$, the same extremum relations for $z,y$ give

$$
x,y,z\ \ge\ m=\exp[-M(1/b+1/c)]>0.
$$

Taking a maximum of $M$ and a minimum of $m$ on a compact positive parameter neighborhood gives one closed cube $Q$ in the interior containing every periodic orbit, independently of its period.

## Why every nearby cycle must be local

Fix a critical pair $\theta_0=(b_0,c_0)$ with $b_0+c_0=1$. Its equilibrium $E=(1,1,1)$ is globally asymptotically stable in the positive orthant by Boros and Hofbauer, Theorem 13(v), which includes equality. Asymptotic stability gives uniform attraction on the compact set $Q$. Indeed, for a given neighborhood of $E$, stability supplies a smaller neighborhood whose points remain in the given neighborhood. Each point of $Q$ enters the smaller neighborhood and, by continuous dependence, an open neighborhood of that point enters at the same time. Taking the maximum of the entry times in a finite subcover proves uniformity. [Boros and Hofbauer, Theorem 13](https://arxiv.org/pdf/2202.11034#page=12)

For any neighborhood $U$ of $E$, choose a smaller ball with closure in $U$ and a finite time $t_*$ at which the critical flow carries all of $Q$ into that ball. Continuous dependence on parameters and initial states over this finite time gives $\phi_\theta(t_*,Q)\subset U$ for all $\theta$ near $\theta_0$. Every periodic orbit $\Gamma_\theta$ satisfies

$$
\Gamma_\theta=\phi_\theta(t_*,\Gamma_\theta)
   \subset\phi_\theta(t_*,Q)\subset U .
$$

This rules out a second, distant cycle and also a sequence with increasing periods that never enters the local Hopf neighborhood.

For completeness let $s=b+c$, $a=b/s$, $p=bc=s^2a(1-a)$. The characteristic polynomial at $E$ is $P(\lambda)=\lambda^3+s\lambda^2+p\lambda+p$. At $s=1$ its roots are $-1,\pm i\sqrt p$. Holding $a$ fixed, implicit differentiation gives $\partial_{1-s}\operatorname{Re}\lambda=p/[2(1+p)]>0$ at the crossing. The nondegenerate supercritical Hopf bifurcation for this system is the result of Wilhelm and Heinrich, also stated in Theorem 13(iv) above. The local Hopf theorem, with $a$ as a supplementary smooth parameter, gives a phase-space neighborhood containing precisely one small cycle on the oscillatory side for parameters near this critical point. In the parameter-dependent center manifold the return map has a unique small nonzero fixed radius, and all sufficiently small periodic orbits lie in that manifold. Applying the preceding inclusion with that phase-space neighborhood proves global uniqueness for these parameters. The union of the resulting open parameter neighborhoods contains the compact set $\{(a,1-a):a\in K\}$, hence contains a strip of the asserted positive width in $(a,s)$ coordinates. [Wilhelm and Heinrich, local bifurcation analysis](https://doi.org/10.1007/BF01165179) · [Kuznetsov, Chapters 3 and 5](https://sites2.icmc.usp.br/tiago/index.html/assets/kuznetsov.pdf)

The quantitative step for an explicit strip would be to certify a local Hopf neighborhood and one finite-time inclusion $\phi_{\theta}(t_*,Q)\subset U$ on the proposed parameter set. The existing PR instead supplies an explicit box centered at $(2/5,2/5)$. Its result, the parameter-exchange proof, and the period and amplitude bounds address different statements. The reviewed sources establish the local Hopf branch and describe the general counting problem as open. No claim of publication priority or formal certification is made for this compactness corollary. [PR 126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126) · [Parameter exchange](WilhelmExchange.lean) · [Existing period and amplitude bounds](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle) · [Smith, Theorem 1.1](https://arxiv.org/pdf/1109.5204#page=2)

## Normal-form check in the scalar coordinates

The sign and scale of the local branch can also be checked directly. At a fixed ratio $a=b/(b+c)$ put $h=a(1-a)$ and $\omega=\sqrt h$. At the critical point $s=1,p=h$, write the scalar equation in companion coordinates $(u,u',u'')$ with linearization $J$. Normalize the right eigenvector of $i\omega$ to $v=(1,i\omega,-h)$. If $\ell$ is the left eigenvector with $\ell v=1$, then $\ell e_3=1/P'(i\omega)$ by the companion resolvent formula. The quadratic and cubic derivatives are $B(d,e)=-h d_1e_1 e_3$ and $C(d,e,f)=-h d_1e_1 f_1 e_3$, with the terminal $e_3$ denoting the third standard basis vector.

In the usual Hopf coefficient formula the three contributions are $C(v,v,\bar v)$, $-2B(v,J^{-1}B(v,\bar v))$ and $B(\bar v,(2i\omega-J)^{-1}B(v,v))$. Their third components are $-h$, $2h$, and $-h/[3(1+2i\omega)]$. The last identity uses $P(2i\omega)=-3h(1+2i\omega)$. Therefore

$$
G_{21}=\frac{h[1-1/(3(1+2i\omega))]}{-2h+2i\omega},\qquad
\operatorname{Re}G_{21}=-\frac{2h^2}{(1+h)(1+4h)}<0.
$$

In unscaled time the radial cubic coefficient is $\operatorname{Re}G_{21}/2$. Combined with the crossing speed above and the leading observable $u=z+\bar z+O(|z|^2)$ in the complex normal-form coordinate, the half peak-to-trough amplitude $A=(\max u-\min u)/2$ on the cycle satisfies

$$
\lim_{s\uparrow1}\frac{A^2}{1-s}=\frac{2(1+4h)}{h}
$$

at fixed $a$. This is a normalized calculation of the known supercritical Hopf bifurcation. The uniqueness proposition additionally uses global attraction at criticality. [Kuznetsov, section 5.4](https://sites2.icmc.usp.br/tiago/index.html/assets/kuznetsov.pdf)

## A scalar test for transverse attraction away from Hopf

On a nonconstant orbit of period $T$, use coordinates $(\log x,y,z)$. The divergence is $-s$, and the second additive compound of the Jacobian on the coordinate pairs $12,13,23$ is

$$
\begin{pmatrix}-b&b&0\\0&-c&-1\\-cx&0&-s\end{pmatrix}.
$$

Replace the third compound coordinate $w_{23}$ by $C=-w_{23}/c$, writing $A=w_{12}$, $B=w_{13}$. The result is a cooperative, irreducible periodic system

$$
A'=b(B-A),\qquad B'=c(C-B),\qquad C'=x(t)A-sC .
$$

Its period matrix is strictly positive because the three positive off-diagonal entries form a directed cycle at all times. Take its positive Perron Floquet solution, of the form $e^{\lambda t}$ times a positive periodic vector. Then $g=A'/A$ is periodic, $g>-b$ and $\langle g\rangle=\lambda$, where brackets denote the period mean. Eliminating $B,C$ gives $(D+b)(D+c)(D+s)A=p x(t)A$. In the divided equation $A''/A=g'+g^2$, $A'''/A=g''+3gg'+g^3$. The three derivative terms have zero average, as does $x-1$ by the identity for $W$ above. Therefore

$$
(p+s^2)\lambda=p(1-s)-\langle g^2(g+2s)\rangle .
$$

The damping term $\langle g^2(g+2s)\rangle$ is strictly positive. Indeed $g+2s>b+2c>0$, and $g\equiv0$ would force successively constant $A,B,C,x$. For a nonconstant cycle, the eigenvalues of its compound period matrix are $m_1,m_2,m_1m_2$, where $1,m_1,m_2$ are the ordinary multipliers and $m_1m_2=e^{-sT}<1$. Thus $\lambda<0$ holds exactly when both transverse multipliers lie strictly inside the unit circle. On the oscillatory side this gives an explicit test for attraction,

$$
\langle g^2(g+2s)\rangle>bc(1-b-c).
$$

Proving this strict inequality on every positive cycle would prove uniqueness. Smith's Theorem 1.1(c) gives convergence to a cycle from every interior initial point outside the equilibrium's stable manifold. That stable manifold is a smooth one-dimensional immersed manifold. Its complement in the positive octant is path connected. Given two points outside the stable manifold, the rays from either point through its countably many smooth curve charts sweep out a set of three-dimensional measure zero (each chart and ray parameter give a smooth two-parameter map). Choose a third point of the octant outside those rays. The two line segments through that point avoid the stable manifold. The disjoint open basins of hyperbolically attracting cycles would then cover this connected complement, leaving just one basin. The inequality for all $s<1$ is an outstanding proof obligation. [Smith, Theorem 1.1(c) and Proposition 1.2](https://arxiv.org/pdf/1109.5204#page=3)
