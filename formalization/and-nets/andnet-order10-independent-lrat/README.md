# Independently checked order-ten AND-net formulas

Each run generates a DIMACS formula for a disjunction of canonical cases. CaDiCaL emits a binary LRAT derivation of the empty clause, and cake_lpr checks it against the original formula. The case counts describe the generator's normalization. The LRAT check verifies each generated formula. The mathematical argument that every minimum counterexample lies in one of the canonical cases is documented separately. [Normalization and SAT encoding](../andnet-order9/SAT-METHOD.md)

## Replay

Run these commands from this directory with Python 3.11 or newer, CaDiCaL 2.1.2 and cake_lpr. Generation and streaming use the Python standard library. The checker is the ARMv8 release assembly from commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`. [Pinned checker source](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2)

```sh
shasum -a 256 -c source-sha256.txt
python3 replay.py 5 inside --seconds 240 --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

The driver accepts a degree, either `inside` or `outside`, a per-solve time limit in seconds, and the paths to the two executables. It also accepts an inclusive `--root-range FIRST LAST` for partial runs. It writes three files per group in [logs](logs), overwriting the same group on a repeat. The JSON record contains the SHA-256 digests of the original DIMACS, raw binary LRAT and verifier output, their sizes where applicable, case counts and elapsed times. The original verifier requires solver exit 20 with `s UNSATISFIABLE` and checker exit 0 with `s VERIFIED UNSAT`. [Verifier source](source/check_streamed_lrat.py)

The generator invocation for every group is equivalent to

```sh
python3 -B source/sat_face_cases.py 10 DEGREE POSITION --short-cycles 4 [--anchor-order] --dimacs formula.cnf
```

Replace the bracketed option with `--anchor-order` for degrees five and six, and omit it for every other degree. The exact snapshot predates the optional height-order and singleton-SCC extensions. See [source hashes](source-sha256.txt). The hashing proxy forwards the proof bytes unchanged through named pipes to the checker, so the local replay retains no full proof file. With sufficient storage one can also use the generator above, run `cadical -q --lrat formula.cnf proof.lrat`, and then run `cake_lpr formula.cnf proof.lrat`.

## Executables

The run used Python 3.14.6 on Darwin arm64. Local CaDiCaL came with the Lean 4.33.1 toolchain under `.lean-tools/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical`. The checker executable was staged at `/private/tmp/lts-andnet-lrat-overlap/cake-src/cake_lpr`. These SHA-256 values identify the run's executables and checker sources.

| File | SHA-256 |
|---|---|
| CaDiCaL 2.1.2 executable | `3ad7b97a2fb92d97554fb8c6de1fee36217de80952568eef4067634664d6661e` |
| cake_lpr executable | `c8e19e2afba016c1733b75a22176850591b69d0c9cc4deeb5850859c73f377b4` |
| cake_lpr_arm8.S | `50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b` |
| basis_ffi.c | `bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc` |

## Coverage

Degree nine has no outside candidate because all nine other vertices are inputs to the distinguished row. On the inside a positive literal from the distinguished vertex would make a local negative two-cycle at zero. With this literal excluded, the second row has at most eight available negative inputs, fewer than the chosen minimum degree of nine. The generator returns zero cases. The inside formula with an empty selector clause also passed the checker.


All 670 canonical cases at normalized degrees four through nine have checked refutations. Times below sum the solver and checker pipeline elapsed time across groups of the indicated kind. Some groups ran concurrently.

| Degree | Inside cases | Outside cases | Inside check (s) | Outside check (s) |
|---:|---:|---:|---:|---:|
| 4 | 100 | 255 | 585.97 | 743.50 |
| 5 | 50 | 146 | 38.01 | 52.41 |
| 6 | 20 | 69 | 10.37 | 5.98 |
| 7 | 6 | 22 | 3.66 | 9.31 |
| 8 | 1 | 1 | 2.96 | 5.25 |
| 9 | 0 | — | 3.16 | — |

The 19 accepted formulas generated 1,516,258,332 total binary LRAT bytes. The [certificate manifest](certificate-sha256.tsv) includes the input and proof byte counts, hashes, DIMACS dimensions, verifier output hashes, and timing of each check. Its SHA-256 is `e73ae8530e6bc8a6a55b28d25d3cb13b5189facb30aac5f9045eb358c305002d`.

Degree four used disjoint, inclusive second-row ranges. Inside used `0–1`, `2–3`, `4–8`, and `9–13`. Outside used `0–4`, `5–8`, `9–14`, `15–17`, `18–21`, and `22–39`. The two whole-group attempts with 180-second limits and two broader outside ranges with 210-second limits ended with solver UNKNOWN. Their logs are retained, and the accepted ranges cover all their cases.

Run `python3 -B make_manifest.py` to validate the stored outputs and regenerate the manifest. It checks each verifier output hash, tests the recorded case counts, and verifies that the selected ranges cover each second-row index exactly once. Degrees two and three require separate verification to exclude order ten.
