# Order-nine AND-network case split

As in the dimension-eight proof, choose a normalized minimum counterexample and label a smallest row true at zero as row zero. Its degree is $k$. At the state with only coordinate zero set, choose a second true row, preferring the input group of row zero. These choices and the remaining relabelings produce 44 second-row cases at degree two and 46 at degree three. [Prior normalization and exact SAT encoding](../andnet-outgoing/CERTIFICATE.md)

## Clamped fixed point as the final case split

Clamp coordinate zero to zero and take a fixed point of the restricted map. Such a point exists because the restriction inherits the local-cycle condition and has smaller dimension. Every retained row agrees with its coordinate. Row zero must then disagree and have value one, so none of its negative inputs is set in this state.

The positive dependency graph has at least two sources. In a finite acyclic positive graph, a unique source would reach every vertex, including the source's negative parents. Any negative arc has endpoints with disjoint positive descendant cones, counting the endpoints themselves. A proof uses the restricted fixed point in the face that clamps a purported common descendant to zero. Each proper positive ancestor then has value one and a true row. Either that contradicts a needed negative literal, or the negative edge out of the clamped vertex completes an active negative cycle. [Lean proof](../AndNetDescendantCones.lean)

Each source has a true row at zero, so zero cannot be the fixed point of the face that omits only row zero. Classify the face state by the number of ones in each of the surviving vertex groups. Both root choices are preserved by relabeling within a group. Sorting the state bits in each group gives one representative per count. Within the resulting subgroups, relabel in a topological ordering of the positive arcs. The audit enumerates every face state independently to check that its group counts are covered.

These splits yield 106 inside and 296 outside cases at degree two, and 87 inside and 220 outside cases at degree three. The incremental CaDiCaL search returned UNSAT in all 709 cases. In the solver, each short signed cycle also gives a direct clause in the literal choices. Either one required edge is missing or the conjunctions needed to activate the cycle ask for opposite values of one input. The clauses for cycles with three or four edges are redundant with the full state-local cycle encoding and improve propagation.

An optional auxiliary encoding expands positive inputs out of the fixed-point equations. A row's expanded negative inputs are the inhibitors of its positive ancestors. Replacing every row by the conjunction of those negated inputs preserves exactly the fixed points. The checks below do not require this option. [Lean fixed-point equivalence](../AndNetNegativeClosure.lean)

## Replay

Run from the `andnet-outgoing` directory with `python-sat` available for the incremental search.

```sh
python3 sat_face_cases.py 9 2 inside --short-cycles 4
python3 sat_face_cases.py 9 2 outside --short-cycles 4
python3 sat_face_cases.py 9 3 inside --short-cycles 4
python3 sat_face_cases.py 9 3 outside --short-cycles 4
```

For a proof-producing replay, add `--dimacs formula.cnf` to one of those commands. The generator uses only the standard library and emits a disjunction of the selected canonical cases. Then run `cadical --lrat formula.cnf proof.lrat` and `cake_lpr formula.cnf proof.lrat`. Optional `--root-range FIRST LAST` selects a contiguous, inclusive range of second-row cases for independent proof checks. Solver status `UNKNOWN` leaves a case open.

The recorded [search logs](sat-logs) use disjoint row ranges for degree two. Run `python3 audit_coverage.py --sat sat-logs --require-complete` from this directory to compare every logged face state against exhaustive state counts and compare the row identifiers against the independent native enumeration. The audit requires every canonical row to be accounted for. [Recorded coverage](sat-coverage.txt)

For degrees four through eight, the native and Python row-domain searches reproduced identical counts. [Enumeration and commands](README.md)
