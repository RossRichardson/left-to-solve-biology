"""Cross-check saved generator/checker receipts and the disjoint canonical partition."""
import hashlib
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"source"/"andnet-outgoing"))
from sat_face_cases import face_cases,second_row_cases


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok,message):
    if not ok:
        raise ValueError(message)


def main():
    broad=HERE/"symbolic-d3-outside-r0-13.json"
    first_groups=((0,13),) if broad.exists() and json.loads(broad.read_text()).get("status")=="VERIFIED UNSAT" else ((0,2),(3,8),(9,10),(11,11),(12,13))
    ranges=(*first_groups,(14,28),(29,41))
    expected={(i,f,s) for i,c in enumerate(second_row_cases(10,3,False)) for f,(s,_) in enumerate(face_cases(3,c))}
    groups=[]
    total=0
    covered=set()
    for first,last in ranges:
        tag=f"symbolic-d3-outside-r{first}-{last}"
        meta=HERE/(tag+".json")
        record=json.loads(meta.read_text())
        gen=HERE/(tag+".gen.log")
        conf,dimacs=map(json.loads,gen.read_text().splitlines())
        args=conf["args"]
        verifier=HERE/(tag+".verify.log")
        require(record["status"]=="VERIFIED UNSAT" and record["check_exit"]==0 and record["lrat"]["solver_exit"]==20,tag)
        require(record["position"]=="outside" and record["degree"]==3 and (record["first"],record["last"])==(first,last),tag)
        require(args["degree"]==3 and args["position"]=="outside" and args["n"]==10 and
                (args["row_start"],args["row_end"])==(first,last) and args["dimacs_only"],tag)
        subset={k for k in expected if first<=k[0]<=last}
        require(not covered.intersection(subset),tag)
        covered.update(subset)
        require(dimacs["cases"]==record["cases"]==len(subset) and dimacs["clauses"]==record["clauses"],tag)
        require(dimacs["sha256"]==record["cnf_sha256"] and sha(verifier)==record["verifier_sha256"],tag)
        require(re.search(r": s VERIFIED UNSAT, [0-9.]+s, cnf sha256 "+record["cnf_sha256"]+r"$",verifier.read_text()),tag)
        require(record["lrat"]["bytes"]>0 and re.fullmatch("[a-f0-9]{64}",record["lrat"]["sha256"]),tag)
        for path,digest in record["sources"].items():
            require(sha(HERE/path)==digest,path)
        require(sha(HERE/"tools"/"check_streamed_lrat.py")==record["stream_sha256"],tag)
        require(sha(HERE/"tools"/"hash_cadical.py")==record["proxy_sha256"],tag)
        total+=record["lrat"]["bytes"]
        groups.append(dict(range=[first,last],cases=len(subset),generator_args=args,metadata_sha256=sha(meta),
                           generator_stdout_sha256=sha(gen),cnf_sha256=record["cnf_sha256"],lrat=record["lrat"],
                           verifier_stdout_sha256=sha(verifier),solver_sha256=record["cadical_sha256"],
                           checker_sha256=record["cake_lpr_sha256"],seconds=record["total_s"]))
    require(covered==expected,"canonical partition mismatch")
    print(json.dumps(dict(n=10,degree=3,position="outside",checked_cases=len(covered),streamed_lrat_bytes=total,
                          groups=groups),indent=2))


if __name__=="__main__":
    main()
