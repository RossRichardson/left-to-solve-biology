# SAT replay for low-degree AND-net cases

A canonical cube fixes a minimum-degree all-negative row, a second row, and one state at which row zero is the sole disagreement. The driver uses the canonical cube generator and combinatorial reductions in the adjacent `andnet-outgoing` directory. It searches the signed Boolean AND-network problem under the minimum-counterexample hypothesis.

Run from the workspace root with Python and Python-SAT available.

```sh
PYTHONPATH=biology-verification/vendor python3 -u biology-verification/andnet-order10-sat-refinement/run_range.py 10 3 inside --row-start 0 --row-end 14 --seconds 80 --budget 450000
PYTHONPATH=biology-verification/vendor python3 biology-verification/andnet-order10-sat-refinement/check_symbolic.py
```

Rows and faces are zero-indexed. Bounds are inclusive. Omitting them processes all cubes for the given dimension, degree and position. Each JSON case line records the row, face, anchor state as a bit mask, SAT status, wall time, conflicts and cumulative cycle cuts. A per-case cap yields `UNKNOWN` and processing continues. The default uses cube units and starts a new CaDiCaL solver per cube. Globally valid cycle and state clauses are carried forward. The optional `--incremental` keeps the solver and passes the cube as assumptions.

## Symbolic face witnesses

For every clamped coordinate set of size one or two and every choice of clamped bits, reserve a symbolic state. The state must agree with the output in every free row. At least one clamped row must disagree, since a full fixed point is forbidden. The existence of these witnesses follows from minimality in smaller dimensions.

A row's output is true precisely when every selected signed input is satisfied. A false output requires an incompatible selected input. A Boolean variable that claims an incompatibility must imply the input was selected with the opposite value. This one-directional representation permits a satisfying extension by setting every actual incompatibility true.

At a singleton witness the clamped vertex is the only disagreement. For every active arc from vertex j to vertex i, the bit measuring its negative sign is the XOR of the source bit and the target row output. Thus the sign parity on a cycle at that state equals the parity of its number of disagreements. Any cycle through the sole disagreement would be negative. To exclude it, mark that vertex and all vertices reachable from it by active arcs. An active arc may neither leave the marked set nor return to its root. In an AND row, a selected arc is active precisely when every other selected input is satisfied. This gives direct clauses using the same row incompatibility flags.

The canonical zero-clamped state fixes the corresponding symbolic witness bits under the cube. Positive height orders apply within the groups of interchangeable vertices. A preorder at each encountered anchor state is also a valid global restriction.

## Refinement and verification

If the relaxation admits a candidate, the driver enumerates compatible simple negative cycles. An active cycle must contain the chosen signed arcs and must admit a common assignment to the other row inputs. A clause rules out the cycle unless an arc is absent or two rows impose opposite values at a shared, unomitted input. It also adds full local preorder constraints for selected states exhibiting the discovered cycles. Both restrictions hold for every valid solution. If the relaxation is UNSAT, the full problem in that cube is UNSAT. A potential SAT witness is independently checked by evaluating every state, flipping each input, and testing the resulting signed local graphs.

The exhaustive `check_symbolic.py` checks each singleton/pair witness relation on all 729 self-free three-vertex AND networks, including empty rows. Its 26,244 comparisons include both plain witnesses and conditional cycle restrictions. The default range driver uses only the singleton cycle restriction. The optional `bench.py --pair-reach` experiment also excludes cycles through one disagreement with the other deleted when both clamped vertices disagree.

The separate `check_cuts.py` exhaustively verifies the structural cycle blocker on all 7,371 side-input contexts for a four-vertex representative cycle of each length 2, 3 and 4. It compares against direct four-bit evaluation, then removes each selected cycle edge in turn and checks that the absent edge disables the cut.

## Length-five cycle clauses

`eager_case.py 10 2 inside 0 2` uses the same face witnesses and adds signed cycle clauses through length five before the first solve. It records the command and the complete canonical cube identifier in JSONL. For each geometric cycle, one auxiliary literal may assert a conflict between the other input requirements of two cycle rows. Every selected odd signing with at least three negative arcs must imply that conflict. The implications defining each pair blocker match the dynamically discovered cuts. Signs impossible in the fixed rows or at a row known true at the anchor can be skipped. Omitting clauses weakens the relaxation and preserves an UNSAT implication. The single-negative case is already covered by the disjoint-positive-descendants condition.

`audit_log.py N DEGREE inside|outside LOG...` rebuilds the canonical tuple set and merges the supplied JSONL files. It rejects contradictory statuses and unexpected tuples. A replay of an unresolved cube can replace its earlier UNKNOWN. The command succeeds only when each expected tuple has an UNSAT verdict.
