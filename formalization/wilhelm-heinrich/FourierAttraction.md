# A transverse-attraction test from the periodic waveform

Let $x=e^u$ on a nonconstant real periodic solution of the normalized oscillator, with least period $T$. Put $s=b+c<1$, $p=bc$, $k=2s-\min(b,c)$, and $H=p(1-s)$. For $j\ge1$ write $\nu=2\pi j/T$ and

$$
X_j=T^{-1}\int_0^T x(t)e^{-i\nu t}\,dt,\qquad
L_\nu=p+s^2-\nu^2+2is\nu .
$$

**Criterion.** The orbit is hyperbolically attracting if, for any $j\ge1$,

$$
p|X_j|>
|L_\nu|\sqrt{\frac H{2k}}
+H\sqrt{1+\frac{9\nu^2}{4k^2}} .
$$

The measured quantity is invariant under phase shifts. This test needs only the waveform $x$ and a period enclosure. For the fundamental mode, the period upper bound on frequency below can replace the period enclosure on the right.

## Proof

Exchange $b,c$ if necessary to arrange $b=\min(b,c)$. The scalar equation for $u$ is unchanged, and the coordinate change conjugates the ordinary variational equations. On the periodic orbit take the positive principal Floquet solution of the compound equations

$$
A'=b(B-A),\quad B'=c(C-B),\quad C'=xA-sC.
$$

Writing $g=A'/A$ gives $g>-b$, and the principal exponent is $\lambda=\langle g\rangle$, with brackets denoting the period mean. The compound multiplier identity implies that $\lambda<0$ is equivalent to hyperbolic transverse attraction. The [scalar Floquet calculation](HopfUniqueness.md) gives

$$
\langle g^2(g+2s)\rangle=H-(p+s^2)\lambda .
$$

Suppose the orbit fails to be hyperbolically attracting. Then $\lambda\ge0$ and $g+2s>k>0$, hence

$$
\langle g^2(g+2s)\rangle\le H,\qquad \langle g^2\rangle\le H/k .
$$

The scalar equation $(D+b)(D+c)(D+s)A=pxA$, divided by $A$, has the following nonconstant Fourier coefficients:

$$
pX_j=L_\nu \widehat g_j+
\widehat{g^2(g+2s)}_j+\tfrac32 i\nu\,\widehat{g^2}_j .
$$

For the last two terms combine their integrands before taking absolute values. Pointwise,

$$
\big|g^2(g+2s+3i\nu/2)\big|
\le g^2(g+2s)\sqrt{1+9\nu^2/(4k^2)} .
$$

The combined coefficient therefore has modulus at most $H\sqrt{1+9\nu^2/(4k^2)}$. The real-valued $g$ has conjugate Fourier coefficients at $\pm j$, so $2|\widehat g_j|^2\le\langle g^2\rangle\le H/k$. The triangle inequality now proves the contrapositive of the criterion.

If several modes are enclosed, the same proof and Bessel's inequality give the stronger sufficient condition

$$
2\sum_{j\in J}
\left(\frac{(p|X_j|-H\sqrt{1+9\nu_j^2/(4k^2)})_+}{|L_{\nu_j}|}\right)^2
>H/k
$$

for any finite $J\subset\{1,2,\ldots\}$, where $(v)_+=\max(v,0)$.

## A rational threshold away from the prior boxes

Multiplying the scalar equation for $u$ by $u'$ and integrating gives $\int (u'')^2=p\int (u')^2$. Wirtinger's inequality for the zero-mean $u'$ yields $\nu_1^2\le p$. The squared modulus $|L_\nu|^2=(p+s^2)^2+2(s^2-p)\nu^2+\nu^4$ increases with $\nu^2$. Thus a sufficient fundamental-amplitude bound valid at any period is

$$
|X_1|>
s\sqrt{\frac{(s^2+4p)(1-s)}{2kp}}
+(1-s)\sqrt{1+\frac{9p}{4k^2}} .
$$

At $(b,c)=(3/20,3/4)$ the right-hand side is $\sqrt{378/1375}+23/220<63/100$, as is seen by squaring the positive difference $63/100-23/220$. **Every periodic orbit with $|X_1|\ge63/100$ at this parameter is hyperbolically attracting.** Proving this single waveform bound for every orbit there would establish uniqueness by the basin argument in the [Floquet note](HopfUniqueness.md). An unvalidated RK4 calculation from $(u,y,z)=(0.4,1,1)$ gave $T\approx20.080$ and $|X_1|\approx0.6773$ on the last sampled oscillation. The numerical value supplies neither a bound on unseen cycles nor an interval certificate.

As a nonvacuity check, fix $a=b/(b+c)$ and put $h=a(1-a)$. The Hopf expansion gives $|X_1|/\sqrt{1-s}\to\sqrt{(1+4h)/(2h)}$ as $s\uparrow1$. This follows from the first harmonic $u=z+\bar z+O(|z|^2)$ and $e^u=1+u+O(u^2)$. The ratio of this leading amplitude to the leading upper threshold is $\sqrt{2-\min(a,1-a)}>1$. Thus actual periodic solutions satisfy the criterion sufficiently near each interior critical point. [Normal-form calculation](HopfUniqueness.md)

PR 126 reports uniqueness on $[0.3998,0.4002]^2$. PR 210 reports $[0.3996,0.4004]\times[0.4008,0.4016]$ using a validated return map. Both were open when inspected. This waveform inequality gives a conditional attraction check at a different parameter. [PR 126](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126) · [PR 210](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/210)
