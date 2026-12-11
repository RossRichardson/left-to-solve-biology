# Order-nine AND-network exclusion

No order-nine AND-network survived the exhaustive search. Python and C++ independently exhausted normalized root degrees four through eight. The SAT search exhausted degrees two and three, returning UNSAT in all 709 cases with zero unresolved. The independent `cake_lpr` replay accepted refutations covering all root degrees. Together with the exclusion through order eight and the twelve-vertex witness, these computations give a minimum dimension in **[10, 12]**. [SAT coverage and reproduction](SAT-METHOD.md) · [Checked certificates](CERTIFICATES.md)

The table gives the native and Python counts for each high root degree separately.

| Root degree | Canonical second-row cases | Internal nodes | Two-row tail tests |
| ---: | ---: | ---: | ---: |
| 4 | 40 | 5,281,420 | 0 |
| 5 | 30 | 754 | 0 |
| 6 | 20 | 0 | 0 |
| 7 | 10 | 0 | 0 |
| 8 | 0 | 0 | 0 |
| **Total** | **100** | **5,282,174** | **0** |

The persisted Python run finished in 206.29 seconds with peak resident memory of 328,925,184 bytes. Two native runs finished in 29.70 and 39.23 seconds, with peak resident memory of 372,604,928 bytes measured on the latter. Both implementations found no survivor in these degrees. Native also reproduced all eight-vertex reference counts, including the 7,007,534 nodes and 6,002 tail tests at degree 2.

## Reproduction

```sh
python3.12 search.py 8 7 6 5 4
clang++ -O3 -std=c++17 -Wall -Wextra -pedantic replay.cpp -o replay
./replay 9 4 8
./replay 9 2 3 --list
./replay 9 3 3 11 46
python3 coverage.py
```

The fourth and fifth numeric arguments are a zero-based residue and modulus for canonical second-row cases. A single-case run uses the total number of cases at its root degree as its modulus. The zero-based index is assigned in the same order as the reference row generator. The text inventory also gives the representative vertex and the positive and negative input masks. The inventory mode only lists cases.

Each shard marked complete exhausts **every** subsequent row at its designated canonical prefix. A run that hits its time limit supplies no exclusion for that prefix. The coverage script merges single-case completion lines across logs, checks their three row identifiers against the inventory, and reports the remaining disjoint cases. Tail tests use the same first-of-final-pair definition as the validated order-eight run.

The Python implementation uses the order-eight sole-disagreement and outgoing-edge checks with smaller bounded caches for order nine. The native implementation uses fixed-width state masks, a bounded direct-mapped witness cache, and a separate full truth-table and local-parity check for any surviving complete assignment. Cache hits compare the complete key. The computation assumes a minimal counterexample and the established exclusions through eight.

## Completed lower-degree prefixes

At degree 2, 11 of 44 canonical second-row cases were exhausted. Their zero-based identifiers are 4, 9, 10, 19, 24, 25, 31, 36, 37, 42, 43. Together they visited 0 internal nodes and reached 0 tail tests.

At degree 3, 21 of 46 canonical second-row cases were exhausted. Their zero-based identifiers are 2, 6, 9, 10, 11, 19, 20, 23, 24, 25, 29, 30, 34, 35, 38, 39, 40, 42, 43, 44, 45. Together they visited 9,865,029 internal nodes and reached 0 tail tests.

The remaining 25 native degree-three cases all exceeded at least one explicit 5- or 15-second limit. Two also exceeded a 20-second follow-up. The separate SAT search covered these cases and the remaining native degree-two cases.
