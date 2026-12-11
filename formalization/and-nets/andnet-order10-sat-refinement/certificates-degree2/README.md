# Order-ten degree-two outside certificate coverage

The [coverage ledger](coverage.tsv) contains one row for every canonical (root-row index, face index, anchor-state mask). Its final column lists all independent checker receipts for that tuple. A missing receipt is marked MISSING. The header records generated CNF hashes, the distinct union, overlap counts, and excluded jobs.

Run the following from this directory to refresh the ledger. The audit uses the standard library and the canonical case generator.

~~~sh
python3 audit_coverage.py --ledger coverage.tsv
~~~

Each successful checker receipt must identify the exact formula basename and SHA-256 emitted by its generator. The verifier reconstructs the selected cubes from the dimension, degree, position and inclusive row and face bounds. It checks the range advertised by the filename, the generator's case counts, and every emitted case tuple when the generation included solver runs. Static DIMACS exports cover the union selected by the generator. The original single-cube eager export for row 14 face 1 gives its count in its startup, case and terminal records.

The audit reads local receipts together with the two published row-14 receipts in the order-ten sat-logs directory. The published input directory can be supplied with the --published option. An empty checker log, an interrupted run and a solver UNKNOWN contribute zero cubes. The --require-complete option returns exit status 2 while any cube lacks a successful receipt.

This audit checks the recorded evidence and its association with the canonical cases. It does not regenerate CNF files or rerun LRAT verification.
