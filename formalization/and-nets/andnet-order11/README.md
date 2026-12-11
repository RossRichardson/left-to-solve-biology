# Order-eleven Boolean AND-network search

The search partitions the abstract signed Boolean AND-network problem by the normalized minimum root degree and the position of the second row. The coverage audit reconstructs each canonical row, face and anchor-state tuple before counting its verdict.

The six JSONL logs in `published-initial` contain the degrees 7–10 baseline. Their Git blob hashes and the accompanying coverage summary were verified against the pinned publication. [Published baseline](https://github.com/RossRichardson/left-to-solve-biology/tree/6e5eb8f43f7b76d9dc5b68466b9347a31e3832fe/formalization/and-nets/andnet-order10/order11-initial)

The degree-five and degree-six JSONL logs at the top level are fresh local runs. Each log records the solver settings and the verdict per canonical case. These are solver results. The coverage audit checks case identities and verdict consistency. It does not independently check UNSAT proofs.

Run from the workspace root. Set `degree` to `5` or `6` and `position` to `inside` or `outside`.

```sh
PYTHONPATH=biology-verification/vendor python3 -u \
  biology-verification/andnet-order10-sat-refinement/run_range.py \
  11 "$degree" "$position" --incremental --closure-only --negative-guards \
  --seconds 100 --budget 650000

python3 biology-verification/andnet-order10-experimental/audit_coverage.py \
  biology-verification/andnet-order11 \
  biology-verification/andnet-order11/published-initial \
  --n 11
```
