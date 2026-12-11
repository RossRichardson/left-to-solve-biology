"""Check the three specified disjoint symbolic groups with at most two concurrent jobs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import subprocess
import sys


if __name__=="__main__":
    script=Path(__file__).with_name("replay_symbolic.py")
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument("--groups",nargs="+",default=["0-13","14-28","29-41"])
    opts,rest=parser.parse_known_args()
    groups=[tuple(map(int,item.split("-"))) for item in opts.groups]
    def run(group):
        first,last=group
        return subprocess.run([sys.executable,"-B",str(script),str(first),str(last),*rest]).returncode
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(run,groups))
    sys.exit(max(results))
