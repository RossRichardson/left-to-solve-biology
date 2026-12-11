# Expanding a positive DAG at a singleton face

Let $r$ be the clamped vertex, $x_r=b$, and let every other row agree with its output. For a target $i$, let $E_i$ contain the negative inputs of $i$ and of every positive ancestor of $i$. Define $E_i^{(r)}$ the same way, retaining a negative edge $j\to a$ if an all-positive path from $a$ to $i$ avoids $r$. A length-zero path is allowed. The terminal vertex $i$ may equal $r$, in which case its inhibitors and those of all its ancestors are included. A negative literal may read $r$ directly.

Write $S=\{j:x_j=1\}$. Unrolling the AND equations yields the exact identity

$$
F_i(x)=1\quad\Longleftrightarrow\quad
\bigl(b=1\ \lor\ r\text{ is not a strict positive ancestor of }i\bigr)
\ \land\ (S\cap E_i^{(r)}=\varnothing).
$$

Expand a positive parent by its update whenever it differs from $r$. At $r$ use the prescribed bit and stop that branch. Finiteness and the positive DAG terminate the expansion. Every remaining literal is either the prescribed bit of $r$ or a direct negative literal read along a retained path. Repeated literals do not affect the conjunction.

## Existing flags

With the zero-face expansion, all strict positive descendants of $r$ are false. Elsewhere $E_i^{(r)}=E_i$ and the inhibitors determine the output exactly. At the root the output must be one, so every proper positive ancestor is true and its path into $r$ is locally active. Reachability back to such an ancestor from $r$ would produce a directed cycle through the sole disagreement, which has odd parity. This justifies the two ancestor clauses involving the witness bit and the singleton reachability cut.

With the one-face expansion, every false output has an active member of $E_i^{(r)}$, hence of $E_i$. If a true free row has an active inhibitor in $E_i$, its inhibitory paths must pass through $r$. Then $r$ is a strict positive ancestor of $i$ and the inhibitor belongs to $E_r$. These are the two coded implications. At the clamped root itself, $E_r^{(r)}=E_r$, and its false output requires an active inhibitor.

**A stronger necessary clause for the one-face witness.** Suppose $x_i=x_j=1$, $j\to a$ is negative, $a\ne r$, $i\ne r$, and $a$ reaches $i$ positively. Then $a$ must reach $r$ positively. Otherwise every path from $a$ to $i$ avoids $r$ and $j\in E_i^{(r)}$, contradicting $x_i=1$. With distinct $a,i,r$ this gives the clause

$$
\neg x_i\lor\neg x_j\lor\neg L^{-}_{a,j}\lor
\neg R_{a,i}\lor R_{a,r}.
$$

Here $R$ is exact global positive reachability, already available with negative closure enabled. This tests the individual negative edge. The current one-face clause only tests membership of $j$ in $E_r$ and reachability from $r$ to $i$. For example, negative edges from $j$ into both $a$ and $r$, followed by positive edges $a\to i$ and $r\to i$, meet the current two conditions, while the path through $a$ independently forbids $x_j=x_i=1$. The stronger clause is derived here. The benchmark used only existing flags.

The independent [four-vertex regression](check_clamped_expansion.py) checks the exact identity by computing paths after deleting the clamped vertex as an intermediate. Direct row evaluation agrees at 76,032 zero-root witnesses and 110,592 one-root witnesses across all 46,656 signed networks consistent with one topological order on positive edges. The search for singleton witnesses permits fixed points elsewhere in these networks. The existing [clause-specific regression](../andnet-order10-sat-refinement/check_expanded.py) also passed on this domain.

## Order-eleven benchmark

The degree-two inside cube at row 0, face 0, anchor mask 8, was solver-UNSAT with and without the two flags. Both runs used the cadical195 solver, hybrid mode, symbolic singleton reachability and one seeded anchor state. Both stopped before producing any candidate model or adding any dynamic cycle cut. The reductions and initial clauses sufficed for this cube. [Exact command options and coverage tuple](degree2-inside-r0-f0-benchmarks.jsonl)

| Flags | Initial clauses | Conflicts | Wall time |
| --- | ---: | ---: | ---: |
| [Without expansion](degree2-inside-r0-f0-control.bench.jsonl) | 477,155 | 72,283 | 15.033 s |
| [Both expansions](degree2-inside-r0-f0-expanded.bench.jsonl) | 487,176 | 41,542 | 12.048 s |

The two runs count as one solver-refuted case. These runs emitted no LRAT proof. The comparison does not measure the effect of either flag alone.
