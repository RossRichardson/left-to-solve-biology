# Ruet’s four-strand copy architecture requires twelve vertices

Consider Boolean networks with four disjoint strands, indexed by \(i\in\mathbb Z/4\mathbb Z\). Each strand \(V_i\) contains a core vertex \(x_i\) and any number of helpers. In a topological order of a strand with \(x_i\) first, each helper updates to the conjunction of a nonempty set of earlier vertices in the same strand, all read positively. For each core vertex \(x_i\), choose arbitrary nonempty provider sets \(S_{i-1,i}\subseteq V_{i-1}\) and \(S_{i-2,i}\subseteq V_{i-2}\). Its update is

\[
f_{x_i}(z)=\bigwedge_{p\in S_{i-1,i}\cup S_{i-2,i}}\neg z_p.
\]

The family allows unequal strand sizes, arbitrary acyclic copy fan-in, and independent provider choices for each core input. At a fixed point, all helpers in \(V_i\) equal \(x_i\) by induction over their order. The core equations are then \(x_i=\neg x_{i-1}\land\neg x_{i-2}\). The all-zero state fails these equations. If \(x_i=1\), they force \(x_{i+1}=x_{i+2}=0\), then \(x_{i+3}=1\), then \(x_i=0\), again a contradiction.

**Theorem.** If a network in this family has no negative cycle in any local interaction graph, each strand has at least two helpers. The dimension is therefore at least twelve.

## Local sign and the earliest provider

A selected input of a conjunction gives an arc in the local graph at a state exactly when every other input literal of that row is true there. Its sign is positive for a positive literal and negative for a negative literal. The state of the selected input itself is immaterial, since flipping it exchanges the two output values.

Fix a nonempty provider set \(S\subseteq V_i\) and let \(p\) be its earliest member in the strand order. If \(p=x_i\), the path from \(x_i\) to \(p\) is empty. Otherwise, follow helper predecessors backward from \(p\) to \(x_i\) and reverse that path. Every side input to a helper on the path precedes \(p\), so it lies outside \(S\). Set all these side inputs to one and all vertices of \(S\setminus\{p\}\) to zero. These prescriptions are compatible. They activate every edge on the positive path from \(x_i\) to \(p\) and satisfy the other negative literals from \(S\) for the outgoing core edge via \(p\). If a strand has no helper, its path is empty. If it has one helper, that helper copies the core directly, so either provider has a path with no side inputs. In both cases the entire strand can be set to zero.

## A negative triangle when a strand is too small

Suppose \(V_r\) has at most one helper. Consider the core cycle

\[
x_r\longrightarrow x_{r+1}\longrightarrow x_{r+2}\longrightarrow x_r.
\]

The respective non-cycle input groups of those three receiving rows are \(V_{r+3}\), \(V_r\), and \(V_{r+3}\). Set all vertices in \(V_r\) and \(V_{r+3}\) to zero, so every non-cycle guard is satisfied. For each strand \(V_r,V_{r+1},V_{r+2}\), apply the earliest-provider rule to the provider set used by its outgoing cycle edge. The rule allows the all-zero assignment in \(V_r\) and only prescribes bits within the other two strands. Thus all prescriptions hold at one state. In its local graph, follow the positive path in each strand, then take the negative edge from its provider to the next core. The concatenation is a directed cycle because the strands are disjoint and each internal path is simple. It has three negative edges and is therefore negative. This contradiction applies to each \(r\).

## Attainment in Ruet’s example

Use two helpers \(a_i,b_i\) per strand, with \(f_{b_i}=x_i\) and \(f_{a_i}=x_i\land b_i\). For a step from \(i\) to \(i+1\), the provider set is \(\{a_i\}\). For a step from \(i\) to \(i+2\), it is \(\{x_i,b_i\}\). This is the twelve-vertex example in Figure 4 of Ruet’s Theorem A. [Ruet, *Negative local feedbacks in Boolean networks*, Section 3.4](https://arxiv.org/html/1512.01573#S3.SS4)

For a direct check, any local negative simple cycle must project to one of the four core triangles above. Indeed, any simple cycle contains a core vertex, as the helper subgraphs are acyclic and only core rows accept cross-strand edges. It can visit each core at most once, and its negative edges are exactly its cross-strand steps. An odd number of such steps is therefore three, with two increments of one and one increment of two modulo four. In a triangle starting at \(r\), the step \(r+1\to r+2\) requires both \(x_r=0\) and \(b_r=0\), since those are the other input group of row \(x_{r+2}\). To take the step \(r\to r+1\), the cycle must reach \(a_r\) from \(x_r\). The direct positive arc requires \(b_r=1\). The alternative through \(b_r\) requires \(x_r=1\) for its final positive arc. Neither route is active at that same state. Hence no negative triangle lifts locally, and the lower bound is attained.

## Extension to monotone and phase-complemented copies

The obstruction still holds if each helper is any nonconstant monotone Boolean function of earlier same-strand vertices, with its inputs taken to be its essential dependencies. A nonconstant monotone function agrees with the common bit on the all-zero and all-one inputs, so the fixed-point reduction is unchanged. For the earliest provider \(p\), follow the **earliest** essential predecessor at each step backward. The side-input sets along the path are pairwise disjoint. If a side input \(q\) occurred at an earlier gate and at a later gate, then \(q\) would precede the earlier gate and hence precede the chosen predecessor of the later gate, contradicting its choice. Each chosen edge can be activated positively by some assignment of its side inputs, by essentiality and monotonicity. All these side inputs precede \(p\), so their assignments combine with the zeros on \(S\setminus\{p\}\). With one helper the only nonconstant monotone gate of the core is the identity, so the small-strand case is unchanged.

Complementing any set of coordinates by conjugation also preserves the conclusion. At the corresponding state, an arc from \(j\) to \(k\) changes sign exactly when one of \(j,k\) was complemented. The changes cancel around a cycle, and conjugation preserves fixed points. This covers signed realizations that become monotone copy strands with the stated core rows after reorientation. It leaves open realizations with cross-strand helper inputs, different core dependency patterns, or helper interactions that cannot be reoriented this way.
