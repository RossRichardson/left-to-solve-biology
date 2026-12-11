# Order-ten AND-network search

The independent LRAT replay covers all 670 canonical cases at normalized root degrees four through nine. Degree three has 146 inside and 374 outside cases. Degree two has 161 inside and 457 outside cases. The degree-three inside search closed all 146 cases. See the coverage snapshot for the other low-degree runs. [Independent higher-degree certificate](../andnet-order10-independent-lrat/README.md) · [Audited search snapshot](snapshot-coverage.txt)

The case split and zero-clamped anchor are the same as in the order-nine search. The low-degree driver represents a fixed point of each restriction by symbolic Boolean coordinates. At a singleton-face witness only its clamped coordinate disagrees. An active directed cycle through that vertex would have odd sign parity. A reachability cut forbids all active paths returning to it. If the clamped vertex has no self-input, flipping it must change another row's output, since otherwise the flipped state is a fixed point. [Case split](../andnet-order9/SAT-METHOD.md) · [Lean proofs for local paths and a sole disagreement](../AndNetWitnessPaths.lean)

The solver initially enforces local-cycle constraints on the anchor states and uses direct globally valid signed-cycle clauses or further state preorders to reject invalid models. An UNSAT result refutes that entire canonical case. A SAT result is reported only after direct evaluation of the original map and its signed local graphs. Results ending at a conflict or time limit remain open. [Driver and exact clauses](../andnet-order10-sat-refinement/run_range.py)

```sh
PYTHONPATH=/path/to/python-sat python3 -B ../andnet-order10-sat-refinement/run_range.py 10 3 inside --seconds 80 --budget 450000
python3 -B audit_coverage.py sat-logs
```

The optional closure-only mode uses the exact all-negative expansion of the acyclic positive graph to rule out fixed points. It adds original row truth tables only at states needed for the local checks. [Lean fixed-point equivalence](../AndNetNegativeClosure.lean)

Three known twelve-vertex witnesses were also checked directly over every state and proper coordinate face. Each restriction had a fixed point. For each witness the search tried all 264 choices to identify one coordinate with another or its complement. Every distinct resulting map had a fixed point or a negative local cycle. [Restriction and merge controls](restriction-and-merge-controls.jsonl)

The supported general bound remains **[10, 12]**. [Complete order-nine certificate](../andnet-order9/CERTIFICATES.md)
