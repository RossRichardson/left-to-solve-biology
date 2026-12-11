# Independently checked order-nine refutations

CaDiCaL 2.1.2 generated binary LRAT refutations. The released ARMv8 `cake_lpr` at commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2` accepted all of them. Each degree two through eight is covered. A minimum counterexample at order nine has one of those degrees after unary normalization. Order eight and below are covered by the earlier certificate. [Order-eight evidence](../andnet-outgoing/CERTIFICATE.md) · [Pinned checker](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2)

| Root degree | Canonical cases | Checked proofs |
| ---: | ---: | ---: |
| 2 | 402 anchored | 5 grouped |
| 3 | 307 anchored | 2 grouped |
| 4 | 180 anchored | 2 grouped |
| 5–8 | 60 second-row cases | 60 individual |

The anchor case audit covers both group choices, every second-row pattern, and every compatible orbit of the zero-clamped face state. The counts also agree with the independent row-prefix inventory. [Case coverage](SAT-METHOD.md) · [Recorded audit](sat-coverage.txt)

For degrees two through four, use `sat_face_cases.py` with `--short-cycles 4 --dimacs formula.cnf`. Use the row ranges shown below. Two large outside groups were streamed through a named pipe. The same method can also replay the groups whose proof files were retained. [Exact formula and retained proof hashes](certificate-sha256.tsv)

| Degree | Position | Root-case ranges |
| ---: | --- | --- |
| 2 | inside | 0–1, 2–5, 6–10 |
| 2 | outside | 0–12, 13–32 |
| 3 | inside and outside | all, separately |
| 4 | inside and outside | all, separately |

```sh
python3 ../andnet-outgoing/sat_face_cases.py 9 2 outside --root-range 0 12 --short-cycles 4 --dimacs formula.cnf
python3 check_streamed_lrat.py formula.cnf --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
python3 ../andnet-outgoing/replay_lrat.py 9 --degrees 5 6 7 8 --disjoint-positive-descendants --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

The two streamed groups took 287.17 and 166.84 seconds respectively for generation and checking together. The separate higher-degree replay took 118.36 seconds including formula generation. [Higher-degree formula and proof hashes](certificate-logs/lrat-roots5-8.log)

This is the independent verifier named in the problem's verification note. The ordinary desk Docker entry point mounts one Python file, so direct replay of these proofs uses the external checker commands above. [Problem verification note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/problems/and-net-no-local-negative-cycle-no-fixed-point-min-dimension.json) · [Desk runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/main/tools/biology_run.sh)
