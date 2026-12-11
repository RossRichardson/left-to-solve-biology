"""Build one symbolic grouped CNF and check its binary LRAT as a FIFO stream."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
SOURCE=HERE/"source"
VERIFICATION=HERE.parents[1]
TOOLS=HERE/"tools"


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def run(first,last,limit,cadical,cake,degree=3,position='outside',n=10,dest=HERE,negative_guards=False):
    start=time.monotonic()
    tag=f"symbolic-d{degree}-{position}-r{first}-{last}"
    if negative_guards:
        tag+="-negative-guards"
    dest.mkdir(parents=True,exist_ok=True)
    parser=SOURCE/"andnet-order10-sat-refinement"/"run_range.py"
    stream=TOOLS/"check_streamed_lrat.py"
    proxy=TOOLS/"hash_cadical.py"
    gen_args=[str(n),str(degree),position,"--row-start",str(first),"--row-end",str(last),"--dimacs-only","FORMULA.cnf"]
    if negative_guards:
        gen_args.insert(-2,"--negative-guards")
    record=dict(n=n,degree=degree,position=position,first=first,last=last,status="started",seconds_limit=limit,
                generator_args=gen_args,
                cadical_sha256=sha(cadical),cake_lpr_sha256=sha(cake),sources={
                    str(path.relative_to(HERE)):sha(path) for path in sorted(SOURCE.rglob("*.py"))},
                stream_sha256=sha(stream),proxy_sha256=sha(proxy))
    output=dest/(tag+".json")
    output.write_text(json.dumps(record,indent=2)+"\n")
    with tempfile.TemporaryDirectory(prefix="andnet-symbolic-outside-") as folder:
        cnf=Path(folder)/(tag+".cnf")
        digest=Path(folder)/"digest.json"
        env={**os.environ,"ANDNET_CADICAL":str(cadical),"ANDNET_DIGEST":str(digest)}
        vendor=VERIFICATION/"vendor"
        if vendor.is_dir():
            existing=env.get("PYTHONPATH")
            env["PYTHONPATH"]=os.pathsep.join((existing,str(vendor))) if existing else str(vendor)
        cmd=[sys.executable,"-B",str(parser),*gen_args[:-1],str(cnf)]
        generated=subprocess.run(cmd,capture_output=True,text=True,env=env,check=True)
        (dest/(tag+".gen.log")).write_text(generated.stdout)
        summary=json.loads(generated.stdout.splitlines()[-1])
        with cnf.open() as f:
            h=f.readline().split()
        record.update(cases=summary["cases"],cnf_sha256=sha(cnf),cnf_bytes=cnf.stat().st_size,
                      clauses=int(h[3]),variables=int(h[2]),generate_s=round(time.monotonic()-start,2))
        if record["cnf_sha256"]!=summary["sha256"] or record["clauses"]!=summary["clauses"]:
            raise RuntimeError("DIMACS generation mismatch")
        output.write_text(json.dumps(record,indent=2)+"\n")
        cmd=[sys.executable,"-B",str(stream),str(cnf),"--cadical",str(proxy),"--cake-lpr",str(cake),"--seconds",str(limit)]
        verifier=subprocess.run(cmd,capture_output=True,text=True,env=env)
        log=dest/(tag+".verify.log")
        log.write_text(verifier.stdout+verifier.stderr)
        record.update(status="VERIFIED UNSAT" if verifier.returncode==0 else "unverified",check_exit=verifier.returncode,
                      verifier_sha256=sha(log),lrat=json.loads(digest.read_text()) if digest.exists() else None,
                      total_s=round(time.monotonic()-start,2))
        output.write_text(json.dumps(record,indent=2)+"\n")
        print(tag,record["status"],record["cases"],record["total_s"],flush=True)
        return verifier.returncode


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("first",type=int)
    p.add_argument("last",type=int)
    p.add_argument("--n",type=int,default=10)
    p.add_argument("--degree",type=int,default=3)
    p.add_argument("--position",choices=("inside","outside"),default="outside")
    p.add_argument("--output-directory",type=Path,default=HERE)
    p.add_argument("--negative-guards",action="store_true")
    p.add_argument("--seconds",type=int,default=650)
    p.add_argument("--cadical",type=Path,required=True)
    p.add_argument("--cake-lpr",type=Path,required=True)
    a=p.parse_args()
    sys.exit(run(a.first,a.last,a.seconds,a.cadical.resolve(),a.cake_lpr.resolve(),a.degree,a.position,a.n,a.output_directory.resolve(),a.negative_guards))
