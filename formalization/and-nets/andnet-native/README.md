# Excluding order eight for Boolean AND-nets

The native search exhausts all order-eight root degrees from 2 through 7 and finds no fixed-point-free AND-net without a negative local cycle. The coordinate change below proves those degrees suffice for a minimal counterexample. Together with the verified lower-order enumeration and Ruet's twelve-vertex example, this gives the interval **[9, 12]** for the minimum dimension. The replays are native research evidence for review under the desk's Python-only verification contract. [Candidate 596 and its original reductions](https://github.com/woud420/left-to-solve-biology/tree/54e0e3104a60aa34c264f117717d5a727dce7c1b/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/woud420-1) · [Ruet, Theorem A](https://arxiv.org/abs/1512.01573)

## Why root degree one can be omitted

A unary row depends on one coordinate through either a positive or a negative literal. In a minimal counterexample the directed graph of parent arcs between unary vertices is acyclic. Indeed, every arc along a unary cycle is locally active at every state. An odd number of negative arcs would give a negative local cycle. With even parity one can choose a consistent assignment around the cycle by fixing one coordinate and following the literal signs. All cycle rows then agree with their assigned values independently of every outside coordinate. If the cycle covers the full network this is a fixed point. Otherwise it gives an invariant proper face. Restriction to that face preserves the absence of a fixed point and of negative local cycles, contradicting minimality.

Choose bits $s_i$ and conjugate the map to $G(x)=s\oplus F(x\oplus s)$. Set $s_i=0$ at each non-unary vertex. Process unary vertices in parent-before-child order. For a unary row at $i$ with parent $j$, set $s_i=s_j\oplus\epsilon_{ji}$, where the original sign bit $\epsilon_{ji}$ is 1 for a negative literal. The new literal is positive. Each non-unary output is unchanged apart from input literal sign changes, so every row remains a conjunction. Fixed points correspond under the coordinate bijection. Each active edge $j\to i$ changes sign bit by $s_j\oplus s_i$. These additions cancel around every directed cycle. The existence of a negative local cycle is therefore invariant. [Lean proof of switch normalization and its invariants](../AndNetUnaryNormalization.lean)

At zero some row must be true, or zero itself would be fixed. Such a row has only negative literals. Minimality excludes constant rows, and after the conjugation a unary row has a positive literal. Thus the minimum degree $k$ of a true row at zero satisfies $k\ge2$. Candidate 596 orders its first row by precisely this minimum. For $k\ge2$ its existing row-domain filter already excludes every negative unary row. Consequently, the original enumerator restricted to degrees 2 through 7 covers the entire normalized search.

## Reproduce the baseline

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -pedantic replay.cpp -o replay
./replay 8 2 7
```

The program requires C++17 and the bit-count and trailing-zero intrinsics available in Clang and GCC. It uses unsigned 64-bit words for state sets and row-choice domains. The arguments after the order select an inclusive range of root degrees. Omitting them runs every degree from 1 through the order minus one. Printed counts accumulate within each invocation. The table gives **individual** degree counts from the completed baseline runs.

| Order-eight root degree | Internal search nodes | Two-row tail tests |
| ---: | ---: | ---: |
| 2 | 74,548,133 | 3,955,964 |
| 3 | 4,003,948 | 0 |
| 4 | 260 | 0 |
| 5 | 0 | 0 |
| 6 | 0 | 0 |
| 7 | 0 | 0 |
| **Total** | **78,552,341** | **3,955,964** |

The degree-2 run took 520.15 seconds, and a separate run of degrees 3 through 7 took 9.89 seconds on the local Mac with concurrent work. Each finished with exit status zero. A tail test counts a first row of the last pair for which at least one second row passes the fixed-point coverage test. A tail can examine several candidate pairs.

The search retains the fixed-point and signed-path constraints of candidate 596. If an assignment survives the final two-row test, the program independently evaluates its Boolean map at every state, reconstructs its local edges by one-coordinate flips, and checks for a negative closed walk by reachability on vertex-and-sign pairs. A surviving assignment or an inconsistency stops the run with a nonzero exit status.

## Baseline cross-checks

The original Python and C++ programs reproduced identical cumulative counts after every root degree at orders six and seven.

| Order | Last root degree included | Internal nodes | Tail tests |
| --- | --- | ---: | ---: |
| 6 | 1 | 11,911 | 20,272 |
| 6 | 2–5 | 17,055 | 20,272 |
| 7 | 1 | 1,835,878 | 3,117,832 |
| 7 | 2 | 2,608,932 | 3,121,264 |
| 7 | 3–6 | 2,608,978 | 3,121,264 |

## Additional implementations

`outgoing.cpp` also requires every vertex to have a negative outgoing edge and every unary vertex to have a positive outgoing edge. It precomputes the unions of local edge exclusions for groups of four states. At order seven it visited 2,608,978 nodes and performed 188,509 tail tests. The baseline result above is independent of these outgoing-edge reductions.

`normalized.cpp` applies the same outgoing-edge filters, explicitly excludes every negative unary option, and starts at root degree 2. These commands compile and run it.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -pedantic normalized.cpp -o normalized
./normalized 8
```

At order seven, the independent Python normalized replay and native version both visited 773,100 nodes and performed 1,544 tail tests. Each root degree matched separately.

The complete normalized order-eight run reproduced all six per-degree baseline node counts. Its outgoing filters reduced the tail tests to 1,836,314, all at degree 2. It completed degree 2 in 236.04 seconds and all degrees in 241.70 seconds, with exit status zero. All three native programs compiled as C++17 with Apple Clang 17.0.0 on arm64 Darwin.
