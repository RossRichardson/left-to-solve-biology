# Order-eleven Boolean AND-network search

The search partitions the abstract signed Boolean AND-network problem by the normalized minimum root degree and the position of the second row. The coverage audit reconstructs each canonical row, face and anchor-state tuple before counting its verdict.

The six JSONL logs in `published-initial` contain the degrees 7–10 baseline. Their Git blob hashes and the accompanying coverage summary were verified against the pinned publication. [Published baseline](https://github.com/RossRichardson/left-to-solve-biology/tree/6e5eb8f43f7b76d9dc5b68466b9347a31e3832fe/formalization/and-nets/andnet-order10/order11-initial)

The top-level JSONL logs contain fresh local runs. Each log records the solver settings and the verdict per canonical case. The coverage audit checks case identities and verdict consistency.

All 730 canonical cases at degrees 5–10 have UNSAT verdicts. [Audited coverage](coverage-degrees-5-10.txt)

Nine `cake_lpr` receipts record independent UNSAT checks covering all 340 canonical cases at degrees 6–10. Degree 10 has no canonical cases. [Checker receipts and generation metadata](certificates/)

Run from this directory. Set `degree` to `4`, `5` or `6` and `position` to `inside` or `outside`.

```sh
PYTHONPATH=/path/to/python-sat python3 -u \
  ../andnet-order10-sat-refinement/run_range.py \
  11 "$degree" "$position" --incremental --closure-only --negative-guards \
  --seconds 100 --budget 650000

python3 ../andnet-order10/audit_coverage.py \
  . \
  published-initial \
  --n 11

python3 ./audit_certificate_coverage.py
```

The degree-four runs with expansion use the driver from `source-expanded/andnet-order10-sat-refinement/run_range.py` in this directory and both `--expanded-zero` and `--expanded-one`. The pinned sources are listed in [SHA256SUMS](source-expanded/SHA256SUMS). These runs use Python 3.14.6 and Python-SAT 1.9.dev27 with its CaDiCaL 1.9.5 backend. The initial degree-four logs retain the outcomes observed before switching drivers. [Expansion rationale and soundness checks](singleton-expansion.md)
