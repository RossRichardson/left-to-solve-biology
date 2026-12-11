# Wilhelm–Heinrich uniqueness on a wider rational parameter box

This candidate builds on [biology PR #126, leandromusser-1](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/126) at
commit `7d28fddbddffc1afe0e9e6332a4d3c5272e8ab8c`. It enlarges the box to
**$b,c\in[999/2500,1001/2500]$** in the normalized oscillator
```
x' = x(1-y),   y' = b(z-y),   z' = c(x-z).
```
Its side length is twice that of PR #126, and its area is four times as
large. In the original system $b=\kappa_3/(\kappa_1-\kappa_4)$ and
$c=\kappa_5/(\kappa_1-\kappa_4)$, using [Smith's normalization](https://arxiv.org/pdf/1109.5204)
and scaling the positive equilibrium to $(1,1,1)$.
The interval `["1","1"]` is the number of nonconstant positive periodic
orbits for each fixed $(b,c)$ in this box. The full parameter region
$b+c<1$ remains open.

## Method

The positive periodic-orbit bounds and event order are those developed in
PR #126. On an orbit, the minima of $z/x$ and $y/x$ exceed $c/(1+c)$ and
$bc/((1+b)(1+c))$ respectively, by their differential inequalities.
At the maximum of $x$, $y=1$, giving the bound
$x,y,z<12243001/998001<12.28$. Every orbit crosses the section $x=1$ upward
exactly once per period. Its section point lies in
$Q=[0.0815,1]\times[0.2855,1]$ in $(y,z)$.

For the event order, write the coordinates in cyclic order $(x,z,y)$.
Differences along trajectories satisfy a negative cyclic linear system
with all three coupling magnitudes positive. Away from multiple zeros,
the cyclic sign-change count is 1 or 3. With exactly one zero, the
derivative has the sign of the preceding coordinate times the edge
sign. A crossing therefore changes the incoming signed comparison from
a mismatch to an agreement. The outgoing comparison may change in the
opposite direction, so the count cannot increase. With two zeros, one
zero component has a nonzero first derivative and the other a nonzero
second derivative. The incoming edge of the first component changes from
mismatch to agreement. The edge between the two zero components does the
same, and the third comparison keeps its sign. The count drops from 3
to 1. On a periodic difference neither event can strictly decrease the
count, hence two zeros cannot coincide. The count for the deviation from
equilibrium cannot be 3, since that would fix the sign of $y-1$ and make
$x$ monotone. The six remaining sign patterns force successive
$x\uparrow,z\uparrow,y\uparrow,x\downarrow,z\downarrow,y\downarrow$
crossings. Applying the two-zero argument to differences between time
shifts makes the projection to $(x,z)$ a simple closed curve avoiding
$(1,1)$. Its winding number forces one event cycle per period.

The inherited C¹ return-map computation now uses a 5×5 partition of
the same contraction box as PR #126. It covers both parameter intervals
as constant coordinates and verifies that the image lies in the interior
and the derivative norm is below one. For the exclusion outside that
box, the inherited near-equilibrium and far-section recursion rechecks
every leaf. The far subdivision is allowed to refine recorded leaves
that fail on the expanded box, and its outer edges and event clipping
use bounds valid throughout the expanded parameter range.

## Error control and replay

The inherited integrator computes Taylor enclosures in midpoint–radius
arithmetic. The added crossing-time check uses ball-valued absolute
times to verify that the padded evaluation windows contain the full
rounded time intervals implied by the mean-value bound. The logarithmic
event clip is verified by a finite positive Taylor sum for the
exponential, evaluated with exact rational arithmetic. All failed
enclosures or coverage assertions stop the program before it prints
the claimed interval. The proof uses the entire box even though the
number of leaves can differ across platforms.
