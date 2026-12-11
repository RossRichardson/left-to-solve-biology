#!/usr/bin/env python3
"""Pass LRAT bytes unmodified to the published stream verifier and count/hash them."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

def main():
    dest = Path(sys.argv[-1])
    source_fifo = dest.with_name("from-solver.lrat")
    os.mkfifo(source_fifo)
    digest = hashlib.sha256()
    size = 0
    with dest.open("wb") as sink:
        solver = subprocess.Popen([os.environ["ANDNET_CADICAL"], *sys.argv[1:-1],
                                   str(source_fifo)])
        try:
            with source_fifo.open("rb") as src:
                while block := src.read(1024 * 1024):
                    digest.update(block)
                    size += len(block)
                    sink.write(block)
            sink.flush()
        finally:
            result = solver.wait()
    Path(os.environ["ANDNET_DIGEST"]).write_text(json.dumps(
        {"bytes": size, "sha256": digest.hexdigest(), "solver_exit": result})+"\n")
    return result

if __name__ == "__main__":
    sys.exit(main())
