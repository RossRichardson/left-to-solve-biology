# Dimension ten, degree two, inside rows five through twelve

The selected second rows have 7, 7, 12, 15, 16, 15, 12 and 7 canonical faces, respectively. Together they contain 91 cases. Each grouped DIMACS formula asserts that at least one selected face has a counterexample. CaDiCaL 2.1.2 produces a binary LRAT derivation and cake_lpr checks it against the original DIMACS. Each accepted record identifies the exact formula and binary proof by SHA-256.

The [source snapshot](source) includes the original encoder, its local imports and the streamed LRAT checker. The live encoder and snapshot produced the same SHA-256 for the selection containing all 91 faces. Its DIMACS contains 299,423 clauses and has SHA-256 `e1cc29b9d422f75091078f867d94024ebd3ac427116b2b73a858fdf44d4fd959`. [Source fingerprints](source-sha256.txt)

## Checked results

cake_lpr accepted five grouped refutations, covering all 91 cases. The original 360-second whole-range attempt returned UNKNOWN. The disjoint groups below each produced a checked refutation. [Formula and binary LRAT fingerprints](certificate-sha256.tsv)

| First row | Last row | Cases | Check time in seconds |
|---:|---:|---:|---:|
| 5 | 5 | 7 | 0.73 |
| 6 | 6 | 7 | 127.58 |
| 7 | 7 | 12 | 151.57 |
| 8 | 8 | 15 | 36.63 |
| 9 | 12 | 50 | 6.54 |

## Replay

From this directory, set `PYTHONPATH` to the vendored python-sat directory if the package is not installed. The run used Python 3.14.6 and python-sat 1.9.dev27. The generator imports python-sat as a dependency. DIMACS production uses `run_range.py --dimacs-only`, and external proof generation uses CaDiCaL. The checker and solver binaries are identified in the earlier independent certificate. [Executable fingerprints and pinned checker](../andnet-order10-independent-lrat/README.md)

```sh
shasum -a 256 -c source-sha256.txt
PYTHONPATH=../vendor python3 -B replay.py 7 7 --seconds 330 \
  --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

The flags `--row-start` and `--row-end` are inclusive. The replay program injects them from its first two arguments. Per-range JSON records list exact case counts, formula dimensions, elapsed times, and hashes of the DIMACS, raw LRAT and checker output. Two named pipes carry the proof through a SHA-256 counter to cake_lpr. The temporary formula and pipes are deleted after the run. The [run logs](logs) retain both the generator and independent checker results.


Replay the five ranges in the table using the limits recorded in the manifest. To verify that their saved outputs and row ranges give the full 91-case cover, run

```sh
python3 -B manifest.py d2-inside-r05-05 d2-inside-r06-06 d2-inside-r07-07 d2-inside-r08-08 d2-inside-r09-12
```
