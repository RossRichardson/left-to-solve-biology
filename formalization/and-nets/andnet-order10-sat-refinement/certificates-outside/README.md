# Order-ten, degree-three outside certificates

All 374 canonical tuples across 42 second-row groups are covered by independently checked LRAT proofs. The seven disjoint row ranges contain 25, 53, 14, 12, 23, 136 and 111 tuples respectively. The [partition manifest](partition-manifest.json) records the formula and proof hashes for each range and counts 1,930,996,325 streamed proof bytes.

The enumeration audit checks the two original prefix logs (25 tuples in rows 0–2) and the symbolic search log (349 tuples in rows 3–41). The symbolic search emitted zero SAT relaxation models and zero dynamic cycle cuts. Its 41 local preorders were the 41 distinct canonical anchor states.

For a static certificate, the generator first imposes all anchors' local preorders. It then takes the disjunction of all selected cube-assumption conjunctions using one selector per cube. This can yield a different clause ordering and a larger set of anchor preorders than an earlier individual per-face solve. Every valid counterexample satisfies the local preorder conditions at every state, so UNSAT of this selector formula excludes the selected mathematical cases under the normalization hypotheses. The LRAT checker validates the concrete DIMACS formula.

Run from this directory with Python 3.11 or newer, Python-SAT, CaDiCaL with a binary LRAT writer, and cake_lpr.

```sh
python3 -B run_partition.py --groups 0-2 3-8 9-10 11-11 12-13 14-28 29-41 --degree 3 --position outside --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr --seconds 650
python3 -B make_partition_manifest.py
```

The generator is pinned under `source/`. The original verifier and hashing proxy are included in `tools/`. The metadata records source and executable hashes, the generated DIMACS hash and dimensions, and the streamed raw proof length and hash. The generation log records its expanded generator arguments, including defaults. Proof bytes flow through two FIFOs to the checker and use no proof-size disk allocation. The checker command must return 0 after verifying the UNSAT trace, and CaDiCaL must return 20.

The separate five-case row-29 control uses the established full-state local-preorder generator in `../../andnet-order10-independent-lrat/source/`. Its JSON and verifier log are named `d3-outside-r29-29.*`. The control overlaps the third symbolic partition and contributes no additional tuples.
