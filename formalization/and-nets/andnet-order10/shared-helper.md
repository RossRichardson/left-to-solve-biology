# Replacing two Ruet helpers with one shared vertex

Start with Ruet’s twelve-vertex AND-network. Remove one helper from each of two distinct strands and add a single vertex \(q\). In each retained row, replace every occurrence of a removed helper by one of six choices. Omit it, use its strand core with the original sign, use either sign of \(q\), or use the original signed core together with either sign of \(q\). Require at least one use of \(q\) on behalf of each removed helper. Retain every other literal and exclude contradictory retained rows. The update of \(q\) may use any consistent conjunction of signed literals from the ten retained vertices, including the empty conjunction. [Ruet’s construction](https://arxiv.org/html/1512.01573#S3.SS4)

The enumeration found 784 distinct systems of retained rows. In 472 there is a negative local cycle using only those rows. Of the other 312, there are 24 for which every conjunction at \(q\) produces a fixed point. The other 288 allow no conjunction at \(q\) satisfying both conditions. A second enumeration takes those 312 systems and adds either sign of \(q\) as a single guard to an otherwise \(q\)-free core row. It found 1,396 additional systems of retained rows and no AND-network witness. [Replay source](shared_helper.mjs) · [Recorded counts](shared-helper.replay.json)

## Exact tests

For a conjunction, a selected input gives a local arc wherever all the other literals of its row hold. The first test enumerates simple cycles using just the retained rows and checks whether their activation requirements can hold at one state. Any negative cycle it finds persists for every update of \(q\).

If the retained rows all agree at a state \(x\), the update of \(q\) must be \(1-x_q\) there to avoid a fixed point. Each state requiring output one eliminates every conjunction literal that is false there. Each state requiring output zero requires at least one selected literal that is false there. The replay computes these states by evaluating the retained helper DAG at each of the 32 assignments to the four cores and \(q\). For the first 312 systems it also enumerates all 2,048 states and checks that the two methods agree.

The remaining cycle constraints are exact because a new cycle must pass through \(q\). At each state and for each retained coordinate \(j\), consider the signs of the paths from \(q\) to \(j\) using the retained rows. A positive path forbids a negative local derivative \(j\to q\), giving \(F_q(x_{j=0})\le F_q(x_{j=1})\). A negative path reverses the inequality. A conjunction violates such an inequality exactly when it has selected the disallowed sign of \(j\) and every other selected literal holds. The program checks these clauses by an exhaustive Boolean satisfiability search over the twenty literal choices. The same inequalities can be decided for an arbitrary self-free Boolean update by testing reachability from the mandated true values to the mandated false values.

## An eleven-vertex Boolean control

Twelve systems in the first enumeration admit an arbitrary Boolean update. The replay includes one explicit control and directly evaluates its image and signed local graph at every state. It finds zero fixed points and zero states with a negative local cycle. Its shared update is \(\neg x_3\land\neg b_3\land(\neg x_0\lor\neg b_0)\). The update has 384 true states on its ten inputs, whereas a conjunction of literals has either zero or a power of two true states. This construction leaves the order-eleven AND-network question open.

From this directory, run `node shared_helper.mjs` and compare its output with `shared-helper.replay.json`.
