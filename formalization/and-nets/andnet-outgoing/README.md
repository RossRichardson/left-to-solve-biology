# SAT checks for the minimum AND-network dimension

Both scripts seek a smallest fixed-point-free AND-network with no negative local cycle. They use Boolean functions and signed graphs only. Run them with Python 3.12 and `python-sat` installed.

```sh
python3 sat_check.py 7 --faces 3
python3 sat_cycles.py 7 --eager 4 --faces 4 --unary-duplicates
```

The first encodes all local states at once. At each state, every active edge follows a preorder. The two endpoints of an edge in the same preorder equivalence class have equal colours for a positive edge and different colours for a negative edge. By transitivity every edge on a directed cycle belongs to one class, so the sign around the cycle is positive. Conversely, if every cycle is positive, a topological order of the strongly connected components and consistent sign colours in each component supply the auxiliary values.

The second uses the signed global graph. For an edge on a proposed cycle to be active, each literal of its destination row other than the edge input must hold at a common state. Such a state exists exactly when these literals contain no contradictory pair. For each simple odd-parity cycle the solver encounters, it adds a clause requiring an omitted edge or a contradictory pair. The small cycles can be added up front. The solver cannot reject a genuine counterexample through these clauses, and a surviving model is checked again by direct evaluation of every state and two-layer signed reachability.

Both encodings use minimality to exclude constant rows, self-arcs, positive global cycles, invariant coordinate faces of the specified sizes, and rows removable by substitution. When a coordinate has no negative outgoing edge, substitute its conjunction into its callers at the common lift where that coordinate equals one. When a unary coordinate has no positive outgoing edge, substitute the complement of its single literal at the common lift where it equals zero. In each case fixed points correspond bijectively and reduced signed walks lift without changing parity.

The optional unary rule also eliminates a unary coordinate with mixed outgoing signs if no caller contains an aligned duplicate of its substituted parent literal. At the lift where the coordinate equals its unary update, reduced arcs out of any other coordinate lift directly. Each reduced arc out of the parent lifts either directly or through the unary coordinate. An aligned duplicate is the only case that can block both paths. The Lean theorems `mixed_row` and `noLocalNegativeWalk_mixed` give the conjunction identity and the sign-preserving lift.

The `--normalize-unary` option independently complements unary coordinates to make their update literals positive. The normalized Python search matches the native node and tail counts through dimension seven. [Normalization proof and native replay](../andnet-native/README.md)

The case-split solver's optional `--disjoint-positive-descendants` filter follows from the same face argument. If a negative edge $u\to v$ connects vertices with a common positive descendant $i$, clamp $x_i=0$ and take a fixed point of the restriction. Then $f_i(x)=1$, and each proper positive ancestor of $i$ is one and has a true update. If $u\ne i$, the negative literal in the true update at $v$ contradicts $x_u=1$. If $u=i$, the negative edge and the positive path back to $i$ are active together and form a negative local cycle. The filter is available for experiments. [Exact case-split LRAT replay](CERTIFICATE.md)

At dimension six, eagerly adding all cycle constraints gives UNSAT. At dimension seven, both encodings give UNSAT. The dimension-seven incremental replay above added 6,025 cycle constraints and took 18.36 seconds on the development host. These SAT runs have no independent proof trace attached.
