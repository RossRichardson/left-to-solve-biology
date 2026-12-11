"""Check the three specified disjoint symbolic groups with at most two concurrent jobs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


if __name__=="__main__":
    script=Path(__file__).with_name("replay_symbolic.py")
    def run(group):
        first,last=group
        return subprocess.run([sys.executable,"-B",str(script),str(first),str(last),*sys.argv[1:]]).returncode
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(run,[(0,13),(14,28),(29,41)]))
    sys.exit(max(results))
