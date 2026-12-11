# Four local cycles at a cubic weak focus

At commit 02695a3, PR 229 gives an integer-coefficient cubic with a focus at $(1,1)$ of order four and four independent unfolding directions. Its exact checker reproduced $V_0=V_1=V_2=V_3=0$, $V_4>0$, and a nonsingular unfolding matrix. The base coefficients specify the degenerate focus. The four hyperbolic cycles occur at nearby parameters, with rational choices guaranteed by persistence. The submission takes the focal-value route permitted by the desk brief. It does not exhibit the perturbation producing all four cycles. [PR 229](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/229)

## Direct deduction of four simple return-map zeros

In the certificate's coordinates let $\rho=\sqrt{E}$ and let $v=V_4(0)>0$. Use the inverse function theorem to select unfolding parameters for which

$$
V_m=v\,c_m\varepsilon^{8-2m},\quad 0\le m\le3,\qquad
(c_0,c_1,c_2,c_3)=(576,-820,273,-30).
$$

These coefficients come from $(z-1)(z-4)(z-9)(z-16)$. The parameters approach the base point at rate $O(\varepsilon^2)$, and $V_4=v+O(\varepsilon^2)$. The finite homogeneous identities extend analytically off the base point: in each even degree the gauge-fixed linear system has the scalar $V_m$ as an extra unknown, while the gauge removes the one-dimensional kernel. Each such square system is invertible at the base point, hence nearby.

Start on the return ray at $\rho=\varepsilon R$. Denote by $\Phi_\varepsilon(R)$ the change in the polynomial energy $H$ on one full turn, and by $T_0$ the linearized period at the focus. On each compact positive $R$-interval,

$$
\varepsilon^{-10}\Phi_\varepsilon(R)
=T_0\,v\,R^2(R^2-1)(R^2-4)(R^2-9)(R^2-16)+O_{C^1}(\varepsilon).
$$

Indeed, after scaling the two state coordinates by $\varepsilon$, the transformed field and its first derivative differ from their base linear parts by $O(\varepsilon)$ on fixed compact sets. The angular velocity is bounded away from zero, so on one turn $\rho(t)/\varepsilon=R+O_{C^1}(\varepsilon)$ and the duration is $T_0+O_{C^1}(\varepsilon)$. The order-eleven polynomial remainder in $\dot H$ stays $O_{C^1}(\varepsilon^{11})$ with respect to $R$. Substitution into the exact degree-ten identity gives the displayed approximation. The limiting polynomial has simple zeros at $R=1,2,3,4$. Uniform control of the function and its first derivative supplies a simple zero near each one for every sufficiently small $\varepsilon>0$. Since $H$ increases strictly in $\rho$ on the return ray there, each zero is a hyperbolic cycle. These four cycles persist on an open parameter set, which contains rational points. This argument proves simplicity without counting complex zeros or invoking a symmetry of the half-return map.

## A separate global check at the base point

The abstract cubic at the focus parameter has **exactly five** positive equilibria. The coordinates below are centers of rational isolating boxes of radius $10^{-5}$ in each coordinate. The central equilibrium is exact.

| $x$ | $y$ | Type |
| ---: | ---: | --- |
| 0.933791 | 1.073636 | saddle |
| 1 | 1 | order-four weak focus from the focal certificate |
| 1.225014 | 1.156832 | saddle |
| 1.447265 | 1.838372 | repelling focus |
| 2.202098 | 1.188709 | attracting node |

The [independent standard-library verifier](planar229_equilibria.py) computes both univariate Sylvester resultants by interpolation with a degree-nine bound. Sturm counts bound the positive roots of each resultant, interval signs discard incompatible coordinate pairs, and constant-inverse Newton contraction isolates each surviving equilibrium. Interval bounds on trace, determinant and discriminant determine the four hyperbolic types. Run it with Python 3. The verifier uses integer and rational arithmetic throughout.

In particular the attracting node persists under a sufficiently small local unfolding. Boundedness together with repulsion exterior to the fourth small cycle does not force an additional limit cycle, because a separate attracting equilibrium is present. The global total for this family remains undetermined.

## Comparison with earlier evidence

Craciun and Erban's 2025 Table 1 lists $W(3)\ge3$ and $M(3)\ge3$. The unrestricted cubic Hilbert number belongs to a larger class. [Craciun and Erban, Section 3](https://link.springer.com/article/10.1007/s00285-025-02221-0)

The current exact checker of PR 99 (a05ec15) returned five for $M(3)$ using an implicitly specified order-five focus. PR 109 (19595f3) returned nine for $W(3)$ for a single explicit rational field. Its nine disjoint bands use endpoint displacement signs and a derivative bound to prove simultaneous hyperbolic cycles. The separate local check found strictly signed energy drift throughout all ten intervening gaps in the certified disk. These three PRs were open at inspection. The counts are lower bounds for the corresponding Hilbert numbers. [PR 99](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/99) · [PR 109](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/109) · [Local gap check](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/109)
