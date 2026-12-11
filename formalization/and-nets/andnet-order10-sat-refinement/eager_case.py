"""Run the length-five/six structural cycle refinement on one canonical cube."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"andnet-outgoing"))
from sat_face_cases import face_cases,second_row_cases


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("degree",type=int)
    p.add_argument("position",choices=("inside","outside"))
    p.add_argument("row",type=int)
    p.add_argument("face",type=int)
    p.add_argument("--eager",type=int,choices=(5,6,7),default=5)
    p.add_argument("--seconds",type=int,default=110)
    p.add_argument("--budget",type=int,default=700000)
    p.add_argument("--dimacs-on-unsat", type=Path)
    args=p.parse_args()
    case=list(second_row_cases(args.n,args.degree,args.position=="inside"))[args.row]
    anchor,_=list(face_cases(args.degree,case))[args.face]
    cmd=[sys.executable,"-u",str(Path(__file__).with_name("bench.py")),"hybrid","--symbolic",
         "--symbolic-singleton-reach","--units","--height","--tie-anchor","--anchor-seed",
         "--n",str(args.n),"--degree",str(args.degree),"--position",args.position,
         "--root",str(args.row),"--face",str(args.face),"--eager",str(args.eager),
         "--seconds",str(args.seconds),"--budget",str(args.budget)]
    if args.dimacs_on_unsat is not None:
        cmd.extend(("--dimacs-on-unsat", str(args.dimacs_on_unsat)))
    print(json.dumps(dict(event="start",expected=1,args=vars(args),command=cmd), default=str),flush=True)
    proc=subprocess.run(cmd,stdout=subprocess.PIPE,text=True)
    if proc.returncode not in (0,2):
        raise RuntimeError(proc.stdout)
    setup, result, *metadata = (json.loads(line) for line in proc.stdout.splitlines())
    if setup["anchor"]!=anchor:
        raise RuntimeError("unexpected anchor")
    verdict=result.pop("verdict")
    print(json.dumps(dict(event="case",n=args.n,degree=args.degree,position=args.position,row=args.row,
                          face=args.face,state=anchor,result=verdict,**result)),flush=True)
    for entry in metadata:
        print(json.dumps(dict(event="dimacs", **entry)), flush=True)
    print(json.dumps(dict(event="end",results={verdict:1},expected=1,seconds=result["seconds"])),flush=True)
    return proc.returncode


if __name__=="__main__":
    raise SystemExit(main())
