# Order-ten case-orbit audit

Run `python3 biology-verification/andnet-order10-experimental/check_case_orbits.py` from the workspace root. It needs the Python standard library and the sibling `andnet-outgoing` source. It enumerates labeled assignments, compares their orbits with the generator, and checks that each orbit is emitted once. It does not invoke a SAT solver.

## Why the cases cover a minimum counterexample

After unary normalization every unary row is positive. A row true at the zero state exists because zero is not fixed. Such a row has only negative inputs and, since constants are excluded, has degree at least two. Choose a minimum-degree row among these, label it zero and call its input set $I$. At the state with only bit zero set, the root is still true. A second row must also be true or this state would be fixed. Choose one in $I$ if possible, otherwise choose one outside $I$. In the outside case every row in $I$ is false at this state.

The second row can read zero positively or omit it. All its other inputs are negative. If it omits zero, its degree is at least the root degree by minimality of the choice. If it belongs to $I$, a positive input from zero makes a local negative two-cycle at the all-zero state, since every other literal in both rows holds there.

Clamp zero to zero and take a fixed point of the restricted map. Minimality gives this witness because face restriction preserves the AND class and every free local arc lifts. The root must update to one, so every bit in $I$ is zero. The witness has at least one bit set. The positive DAG has at least two sources. A unique source would reach each of its own negative parents, contradicting the disjoint-positive-descendants lemma. Both sources update to one at zero.

Distinguish the root, the second vertex, and membership of $I$. Among all remaining vertices, two are interchangeable when they have the same root-input membership, second-row negative-input membership and anchor bit. On $I$ the anchor bit is already zero. The orbit is completely determined by the counts in these classes, the sign choice at zero, and the bit at the second vertex. Equal counts give an explicit bijection by pairing vertices within each class. The verifier enumerates labeled negative subsets and anchor subsets before forming these counts. Within each resulting class, the vertices can still be sorted by longest positive-path height. Every positive arc strictly increases that height, proving compatibility with the within-class topological clauses.

| Root degree | Inside | Outside |
| ---: | ---: | ---: |
| 2 | 161 | 457 |
| 3 | 146 | 374 |
| 4 | 100 | 255 |
| 5 | 50 | 146 |
| 6 | 20 | 69 |
| 7 | 6 | 22 |
| 8 | 1 | 1 |
| 9 | 0 | 0 |

The 1,808 cases count choices of second-row and anchor data up to these permutations. A network can admit several choices. The audit establishes coverage and multiplicity for this combinatorial enumeration. The mathematical reductions and the SAT refutations have separate proof obligations.

## Why a negative parent needs the coded guard

Suppose $u\to v$ is negative. Clamp $v=0$ and choose a fixed point $x$ of the restricted map. Then $F_v(x)=1$, which forces $x_u=0$. The free row $u$ is fixed, so $F_u(x)=0$. If every literal of row $u$ from outside $\{u,v\}$ held, its only false input would be the positive literal $v$, since self-inputs are excluded. Flipping $v$ would change $F_u$ and yield a positive local arc $v\to u$. Flipping $u$ would change the true row $v$ and yield a negative local arc $u\to v$. This negative two-cycle is impossible.

Therefore some signed input $(j,s)$ of $u$, with $j\notin\{u,v\}$, is false at $x$. Row $v$ cannot contain that same signed input because its output is one. This is precisely the existential guard in `add_negative_guards`. Each negative edge can use its own witness.
