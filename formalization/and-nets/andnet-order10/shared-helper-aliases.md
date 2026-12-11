# Order-eleven copy substitutions around the shared helper

All 151,263 networks in this family are fixed-point-free AND networks. Every one has a negative local cycle. The enumeration found a concrete state and checked each arc of its cycle by flipping the source bit and evaluating the destination row.

## Family

Keep the six ordinary helper rows of the relaxed eleven-coordinate example in [shared_helper.mjs](shared_helper.mjs). At a fixed point they imply $x_0=b_0$, $x_2=b_2=a_2$, $x_3=b_3=a_3$ and $a_1=x_1\land q$. Write $G_0,G_2,G_3$ for those three equality classes in that order. The relaxed row for $q$ evaluates there to $\neg x_3\land\neg x_0$, since $b_0=x_0$ and $b_3=x_3$.

For a slot marked $G_i$, independently choose **any nonempty subset** of that class and conjoin the negative literals of the selected vertices. Each slot keeps the same value on the fixed-point equations. Distinct choices give distinct labeled rows because the classes in each row are disjoint.

| Row | Unchanged literals | Negative slots | Number of rows |
| --- | --- | --- | ---: |
| $x_0$ | | $G_2,G_3$ | 49 |
| $x_1$ | $q$ | $G_3$ | 7 |
| $x_2$ | $\neg a_1$ | $G_0$ | 3 |
| $x_3$ | $\neg x_1,\neg q$ | $G_2$ | 7 |
| $q$ | | $G_3,G_0$ | 21 |

The product gives 151,263 variants. Eliminating the six helper values gives the same five fixed-point equations for every variant,

$$
(x_0,x_1,x_2,x_3,q)
= (\neg x_2\land\neg x_3,\;\neg x_3\land q,\;
\neg x_0\land\neg(x_1\land q),\;
\neg x_1\land\neg x_2\land\neg q,\;\neg x_3\land\neg x_0).
$$

Direct evaluation over the 32 possible assignments gives zero solutions.

## Cycle check and replay

For each edge of a proposed directed cycle, collect all literals of its destination row except the one read from its source. If some variable must be both zero and one, that cycle cannot be active. Otherwise setting each required bit to its prescribed value activates every edge. The search enumerates simple cycles starting at their smallest vertex and stops at its first compatible cycle of odd negative parity. It then rechecks that cycle at the constructed state by comparing each destination output before and after its source is flipped. It computes the sign from the source bit and destination output. This independent evaluation succeeded for every variant. The first cycles found had lengths three through seven. A survivor would receive a separate truth-table and signed-reachability check over all 2,048 states.

From this directory run the following command and compare its output with [the saved replay](shared-helper-aliases.replay.json).

~~~sh
node shared_helper_aliases.mjs
~~~

The result excludes precisely the labeled networks in the table with the six helper rows fixed. It leaves the general eleven-vertex case open.
