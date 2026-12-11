"""Audit the exact outside order-ten degree-three enumeration and certificate groups."""
from collections import Counter,defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
VERIFICATION=HERE.parents[1]
sys.path.insert(0,str(HERE/"source"/"andnet-outgoing"))
from sat_face_cases import face_cases,second_row_cases

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    expected={(r,f,state) for r,case in enumerate(second_row_cases(10,3,False)) for f,(state,_) in enumerate(face_cases(3,case))}
    base=VERIFICATION/"andnet-order10-experimental"/"sat-logs"
    legacy=[base/"degree3-outside.log",base/"degree3-outside-refined.log"]
    stream=HERE.parent/"outside-d3.jsonl"
    solved=set()
    for path in legacy:
        for line in path.read_text().splitlines():
            match=re.fullmatch(r"row (\d+) face (\d+) state (\d+): (UNSAT|UNKNOWN), .+",line)
            if match:
                r,f,s=map(int,match.groups()[:3])
                if r<=2 and match[4]=="UNSAT": solved.add((r,f,s))
    assert solved=={k for k in expected if k[0]<=2}
    newer=[]
    for line in stream.read_text().splitlines():
        j=json.loads(line)
        if j["event"]=="case": newer.append(j)
    tuples={(j["row"],j["face"],j["state"]) for j in newer}
    assert tuples=={k for k in expected if k[0]>=3} and len(tuples)==len(newer)
    assert all(j["result"]=="UNSAT" and j["position"]=="outside" and j["degree"]==3 and j["n"]==10 for j in newer)
    assert solved|tuples==expected
    clean=[r for r in range(3,42) if all(j["new_cuts"]==0 and j["models"]==0 for j in newer if j["row"]==r)]
    anchor_states={j["state"] for j in newer}
    report=dict(expected=len(expected),unions_unsat=len(solved|tuples),legacy_rows=list(range(3)),legacy_cases=len(solved),
          stream_rows=list(range(3,42)),stream_cases=len(newer),stream_rows_without_dynamic_cuts=clean,
          stream_models=sum(j["models"] for j in newer),stream_cycle_cuts=sum(j["new_cuts"] for j in newer),
          stream_distinct_anchors=len(anchor_states),stream_final_preorder_states=newer[-1]["states"],
          group_counts={f"{a}-{b}":sum(a<=k[0]<=b for k in expected) for a,b in ((0,13),(14,28),(29,41))},
          inputs={p.name:digest(p) for p in [*legacy,stream]})
    print(json.dumps(report,indent=2))
if __name__=="__main__":
    main()
