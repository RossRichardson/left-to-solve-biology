"""Compare JSONL verdicts with the full canonical partition for one root position."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"andnet-outgoing"))
from sat_face_cases import face_cases,second_row_cases


def audit(n,degree,position,logs):
    expected={(r,f,state) for r,case in enumerate(second_row_cases(n,degree,position=="inside"))
              for f,(state,_) in enumerate(face_cases(degree,case))}
    results={}
    total_seconds=0
    cases=0
    for path in logs:
        for line in path.read_text().splitlines():
            j=json.loads(line)
            if j.get("event")!="case":
                continue
            if (j["n"],j["degree"],j["position"])!=(n,degree,position):
                raise ValueError(f"unexpected case family in {path}")
            k=(j["row"],j["face"],j["state"])
            if k not in expected:
                raise ValueError(f"unexpected case {k} in {path}")
            verdict=j["result"]
            if verdict not in {"SAT","UNSAT","UNKNOWN"}:
                raise ValueError(f"unknown status {verdict}")
            prev=results.get(k,"UNKNOWN")
            if {"SAT","UNSAT"}=={prev,verdict}:
                raise ValueError(f"contradictory verdicts for {k}")
            if verdict!="UNKNOWN" or prev=="UNKNOWN":
                results[k]=verdict
            total_seconds+=j["seconds"]
            cases+=1
    missing=sorted(expected-results.keys())
    unknown=sorted(k for k,v in results.items() if v=="UNKNOWN")
    print(json.dumps(dict(n=n,degree=degree,position=position,expected=len(expected),unique=len(results),
                          repeated=cases-len(results),verdicts=dict(Counter(results.values())),
                          total_case_seconds=round(total_seconds,3),missing=len(missing),
                          unknown_tuples=unknown,first_missing=missing[:1])))
    return len(results)==len(expected) and all(v=="UNSAT" for v in results.values())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("degree",type=int)
    p.add_argument("position",choices=("inside","outside"))
    p.add_argument("logs",type=Path,nargs="+")
    args=p.parse_args()
    sys.exit(0 if audit(**vars(args)) else 2)
