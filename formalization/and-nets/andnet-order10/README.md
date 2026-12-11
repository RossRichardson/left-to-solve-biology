# Order-ten AND-network search

The complete solver enumeration refuted all 1,808 canonical cases, with no unresolved or missing case. The partition uses a normalized minimum-degree root. It has 161 inside and 457 outside cases at degree two, 146 inside and 374 outside cases at degree three, and 670 cases at degrees four through nine. Combined with the order-nine exclusion and Ruet’s twelve-vertex witness, the order-ten computation gives **[11, 12]**. The independent LRAT checker has accepted the 670 higher-degree cases and all 146 degree-three inside cases. Independent checks on the other lower-degree partitions are still underway. [Audited search coverage](snapshot-coverage.txt) · [Complete order-nine certificate](../andnet-order9/CERTIFICATES.md) · [Independent higher-degree certificate](../andnet-order10-independent-lrat/README.md) · [Degree-three inside checker output](sat-logs/degree3-inside-relaxation-cake.log)

The case split and zero-clamped anchor are the same as in the order-nine search. The low-degree driver represents a fixed point of each restriction by symbolic Boolean coordinates. At a singleton-face witness only its clamped coordinate disagrees. An active directed cycle through that vertex would have odd sign parity. A reachability cut forbids all active paths returning to it. If the clamped vertex has no self-input, flipping it must change another row's output, since otherwise the flipped state is a fixed point. [Case split](../andnet-order9/SAT-METHOD.md) · [Lean proofs for local paths and a sole disagreement](../AndNetWitnessPaths.lean)

The solver initially enforces local-cycle constraints on the anchor states and uses direct globally valid signed-cycle clauses or further state preorders to reject invalid models. An UNSAT result refutes that entire canonical case. A SAT result is reported only after direct evaluation of the original map and its signed local graphs. Results ending at a conflict or time limit remain open. [Driver and exact clauses](../andnet-order10-sat-refinement/run_range.py)

```sh
PYTHONPATH=/path/to/python-sat python3 -B ../andnet-order10-sat-refinement/run_range.py 10 3 inside --seconds 80 --budget 450000
python3 -B audit_coverage.py sat-logs --require-complete
```

For the degree-three inside certificate, invoke the same generator with `--dimacs-only degree3-inside-relaxation.cnf` in place of the time and budget flags. Its DIMACS SHA-256 is `e6b8bcbc8e1a313b49a887a1777c0297a1e5874cede2167c65b34f6b5dddf729`. The associated externally checked replay used CaDiCaL 2.1.3 and the pinned ARMv8 `cake_lpr` checker. [Independent LRAT tools](../andnet-order10-independent-lrat/README.md)

The optional closure-only mode uses the exact all-negative expansion of the acyclic positive graph to rule out fixed points. It adds original row truth tables only at states needed for the local checks. [Lean fixed-point equivalence](../AndNetNegativeClosure.lean)

Three known twelve-vertex witnesses were also checked directly over every state and proper coordinate face. Each restriction had a fixed point. For each witness the search tried all 264 choices to identify one coordinate with another or its complement. Every distinct resulting map had a fixed point or a negative local cycle. [Restriction and merge controls](restriction-and-merge-controls.jsonl)

A family-specific proof shows that Ruet’s four-core construction still needs twelve vertices with arbitrary acyclic monotone copy gates inside each strand and arbitrary choices of providers for the two core inputs. [Four-strand lower bound](ruet-copy-obstruction.md) · [Ruet’s construction](https://arxiv.org/html/1512.01573#S3.SS4)

The separate dimension-eleven search has refuted the initial 128 cases at normalized root degrees seven through ten. The remaining order-eleven cases require separate checks. [Initial dimension-eleven audit](order11-initial/coverage.txt)
