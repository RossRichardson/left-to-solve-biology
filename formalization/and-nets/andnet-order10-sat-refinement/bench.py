"""Compare deterministic, exact local-cycle encodings on one canonical face.

Every lazy clause is needed by all networks without a local negative cycle.
UNSAT of a relaxation is conclusive. SAT is returned only after verifying
the original local graphs independently.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "andnet-outgoing"))
from sat_check import build, check_witness
from sat_cycles import signed_cycles
from sat_face_cases import (add_anchor_order, add_height_order, add_negative_closure, add_short_cycles,
                            canonical_cubes, root_constraints, second_row_cases)
from pysat.solvers import Solver


def preorder_state(append, variables, literal, n, x, singleton=False):
    order = {(u, v): variables.id(("preorder", x, u, v)) for u, v in permutations(range(n), 2)}
    color = [variables.id(("color", x, i)) for i in range(n)]
    for u, v, w in permutations(range(n), 3):
        append([-order[u,v], -order[v,w], order[u,w]])
    for u, v in permutations(range(n), 2):
        for b in (0, 1):
            enabled = [-literal(v, u, b), -variables.id(("output", v, (x & ~(1<<u)) | (b<<u)))]
            append([*enabled, order[u,v]])
            gate = [*enabled, -order[v,u]]
            a, c = color[u], color[v]
            append([*gate, -a if b else a, c])
            append([*gate, a if b else -a, -c])


    if singleton:
        for i in range(n):
            witness=variables.id(("fixed face",(i,),x))
            output=variables.id(("output",i,x))
            append([-witness,-output if x>>i&1 else output])
            for j in range(n):
                if j!=i: append([-witness,-order[i,j],-order[j,i]])


def symbolic_faces(cnf, variables, L, n, max_size, singleton_reach=False, only_face=None):
    """Represent each clamped witness by n bits, with exact row semantics."""
    for size in range(1,max_size+1):
        for clamped in combinations(range(n),size):
            for values in product((0,1),repeat=size):
                value=dict(zip(clamped,values))
                key=(clamped,values)
                if only_face is not None and key != only_face:
                    continue
                y={i:variables.id(("symbolic bit",key,i)) for i in range(n) if i not in value}
                # At least one clamped row disagrees; otherwise a full fixed point exists.
                violated=[]
                cut = None
                if singleton_reach and size == 1:
                    root=clamped[0]
                    cut=[variables.id(("symbolic singleton reach",key,i)) for i in range(n)]
                    cnf.append([cut[root]])
                for i in range(n):
                    if i in value:
                        out=variables.id(("clamped output",key,i))
                        violated.append(-out if value[i] else out)
                    else:
                        out=y[i]
                    # A selected incompatible input makes output zero. Conversely
                    # a zero output must have at least one selected incompatible input.
                    reasons=[]
                    parents=[]
                    for j in range(n):
                        if i==j: continue
                        parents.append(j)
                        neg,pos=L(i,j,0),L(i,j,1)
                        if j in value:
                            bad=neg if value[j] else pos
                            cnf.append([-out,-bad]); reasons.append(bad)
                        else:
                            bit=y[j]
                            cnf.append([-out,-neg,-bit]);cnf.append([-out,-pos,bit])
                            flag=variables.id(("symbolic violated input",key,i,j))
                            cnf.extend(([-flag,neg,pos],[-flag,-neg,bit],[-flag,-pos,-bit]))
                            reasons.append(flag)
                    cnf.append([out,*reasons])
                    if cut is not None:
                        # A singleton-mismatch witness admits no local cycle
                        # through the mismatch. The cut marks vertices reachable
                        # from it; an active edge may neither leave the cut nor
                        # return to its root. For an AND row an input is active
                        # exactly when all *other* selected literals are true.
                        target=[] if i==root else [cut[i]]
                        for k,j in enumerate(parents):
                            blockers=reasons[:k]+reasons[k+1:]
                            for bit in (0,1):
                                cnf.append([-cut[j],*target,-L(i,j,bit),*blockers])
                cnf.append(violated)


def model_rows(model, n, L):
    selected = set(model)
    low, high, adj = [0]*n, [0]*n, [[] for _ in range(n)]
    for v in range(n):
        low[v] = sum(1<<u for u in range(n) if L(v,u,0) in selected)
        high[v] = sum(1<<u for u in range(n) if L(v,u,1) in selected)
        for u in range(n):
            bit = 1<<u
            if (low[v]|high[v]) & bit:
                adj[u].append((v, int(bool(high[v]&bit)), low[v]&~bit, high[v]&~bit))
    return low, high, adj


class Cuts:
    def __init__(self, append, variables, literal, n):
        self.append, self.vars, self.L, self.n = append, variables, literal, n
        self.used, self.clashes, self.pairs = set(), {}, {}

    def clash(self, a, b, source):
        key = (a,b,source)
        if key not in self.clashes:
            flag = self.vars.id(("refined clash", *key))
            self.append([-flag, self.L(a,source,0)])
            self.append([-flag, self.L(b,source,1)])
            # Only the forward implications are needed. A true clash can be
            # assigned its flag and an absent clash cannot have a true flag.
            self.clashes[key] = flag
        return self.clashes[key]

    def block(self, a, ua, b, ub):
        key = ((a,ua),(b,ub)) if a<b else ((b,ub),(a,ua))
        if key not in self.pairs:
            flags = [self.clash(lo,hi,s) for s in range(self.n) if s not in (a,ua,b,ub)
                     for lo,hi in ((a,b),(b,a))]
            flag = self.vars.id(("refined incompatible pair", key))
            self.append([-flag,*flags])
            self.pairs[key] = flag
        return self.pairs[key]

    def add(self, cycle):
        if cycle in self.used:
            raise RuntimeError("model violates an already enforced cycle")
        self.used.add(cycle)
        clause = [-self.L(v,u,b) for v,u,b in cycle]
        for j,(v,u,_) in enumerate(cycle):
            for w,s,_ in cycle[:j]:
                clause.append(self.block(v,u,w,s))
        self.append(clause)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["baseline","cycles","states","hybrid"])
    parser.add_argument("--n",type=int,default=10)
    parser.add_argument("--degree",type=int,default=3)
    parser.add_argument("--position",choices=["inside","outside"],default="inside")
    parser.add_argument("--root",type=int,default=0)
    parser.add_argument("--face",type=int,default=0)
    parser.add_argument("--fixed-faces",type=int,default=2)
    parser.add_argument("--short",type=int,default=4)
    parser.add_argument("--budget",type=int,default=300000)
    parser.add_argument("--seconds",type=int,default=55)
    parser.add_argument("--batch",type=int,default=80)
    parser.add_argument("--state-batch",type=int,default=4)
    parser.add_argument("--solver",default="cadical195")
    parser.add_argument("--units",action="store_true")
    parser.add_argument("--height",action="store_true")
    parser.add_argument("--singleton",action="store_true")
    parser.add_argument("--symbolic",action="store_true")
    parser.add_argument("--pair-reach",action="store_true")
    parser.add_argument("--tie-order",action="store_true")
    parser.add_argument("--expanded-zero",action="store_true")
    parser.add_argument("--expanded-one",action="store_true")
    parser.add_argument("--eager",type=int,choices=(5,6,7))
    parser.add_argument("--anchor-parents",type=int,nargs=2,metavar=("VERTEX","MASK"))
    parser.add_argument("--anchor-seed",action="store_true")
    parser.add_argument("--symbolic-singleton-reach",action="store_true")
    parser.add_argument("--tie-anchor",action="store_true")
    parser.add_argument("--seed-weight",type=int,default=-1)
    parser.add_argument("--dimacs-on-unsat", type=Path)
    args=parser.parse_args()
    if args.dimacs_on_unsat is not None and not args.units:
        parser.error("--dimacs-on-unsat requires --units")
    start=time.monotonic()
    n=args.n
    cnf,L,variables=build(n, True, 3, unary_duplicates=True, local=args.mode=="baseline",
                          normalize_unary=True,positive_order=False,fixed_face_size=0 if args.symbolic else args.fixed_faces,
                          disjoint_positive_descendants=True)
    if args.symbolic:
        symbolic_faces(cnf,variables,L,n,args.fixed_faces,args.symbolic_singleton_reach)
    if args.pair_reach:
        if not args.symbolic or args.fixed_faces < 2:
            parser.error("--pair-reach requires --symbolic and --fixed-faces 2 or higher")
        from pair_reach import add_pair_reach
        add_pair_reach(cnf,variables,L,n)
    inside=args.position=="inside"
    root_constraints(cnf,L,n,args.degree,inside)
    add_negative_closure(cnf,variables,L,n)
    if args.expanded_zero:
        if not args.symbolic_singleton_reach or not args.symbolic:
            parser.error("--expanded-zero requires symbolic witnesses and singleton reach")
        from expanded_zero import add_expanded_zero
        add_expanded_zero(cnf,variables,n)
    if args.expanded_one:
        if not args.symbolic:
            parser.error("--expanded-one requires symbolic witnesses")
        from expanded_zero import add_expanded_one
        add_expanded_one(cnf,variables,n)
    if args.short:
        add_short_cycles(cnf,variables,L,n,args.short)
    cases=list(second_row_cases(n,args.degree,inside))
    heights=add_height_order(cnf,variables,L,n) if args.height else None
    cubes=list(canonical_cubes(n,args.degree,cases,[args.root],L,variables,selected_face=args.face,height_order=heights))
    if args.tie_order:
        if not args.height or not args.symbolic:
            parser.error("--tie-order requires --height and --symbolic")
        from sat_face_cases import face_cases
        from tie_order import tie_order
        _,refined=list(face_cases(args.degree,cases[args.root]))[args.face]
        tie_order(cnf,variables,L,n,refined)
    add_anchor_order(cnf,variables,L,n,cubes)
    _,_,anchor,assumptions=cubes[0]
    if args.eager:
        from eager_cycles import add_eager
        add_eager(cnf,variables,L,n,args.degree,cases[args.root],anchor,args.eager)
    if args.anchor_parents is not None:
        target,parents=args.anchor_parents
        if not anchor >> target & 1 or parents < 0 or parents & ~(anchor & ~(1<<target)):
            parser.error("target must be active and parent mask a subset of the other active coordinates")
        for j in range(n):
            if j!=target:
                assumption=L(target,j,1)
                assumptions.append(assumption if parents >> j & 1 else -assumption)
    if args.tie_anchor:
        if args.symbolic:
            for i in range(1,n):
                bit=variables.id(("symbolic bit",((0,),(0,)),i))
                assumptions.append(bit if anchor>>i&1 else -bit)
        else:
            assumptions.append(variables.id(("fixed face",(0,),anchor)))
    initial=set()
    if args.mode!="baseline":
        initial={x for x in range(1<<n) if x.bit_count()<=args.seed_weight}
        if args.anchor_seed: initial.add(anchor)
        for x in sorted(initial):
            preorder_state(cnf.append,variables,L,n,x,args.singleton and not args.symbolic)
    if args.units:
        cnf.extend([lit] for lit in assumptions)
        assumptions=[]
    print(json.dumps({"setup":round(time.monotonic()-start,3),"anchor":anchor,"vars":cnf.nv,"clauses":len(cnf.clauses)}),flush=True)
    verdict="UNKNOWN"
    refinements = []
    with Solver(name=args.solver,bootstrap_with=cnf.clauses) as solver:
        if args.dimacs_on_unsat is None:
            del cnf
            add_clause = solver.add_clause
        else:
            def add_clause(clause):
                cnf.append(clause)
                solver.add_clause(clause)
        models=0
        seen_states=set(initial)
        cuts=Cuts(add_clause,variables,L,n)
        while time.monotonic()-start<args.seconds:
            remaining=args.budget-solver.accum_stats()["conflicts"]
            if remaining<=0:
                break
            solver.conf_budget(min(5000,remaining))
            result=solver.solve_limited(assumptions=assumptions)
            if result is None:
                continue
            if result is False:
                verdict="UNSAT"
                break
            models+=1
            model=solver.get_model()
            low,high,adj=model_rows(model,n,L)
            found=[]
            for cycle in signed_cycles(adj,2,n):
                found.append(cycle)
                if len(found)>=args.batch: break
            if not found:
                check_witness(model,L,n)
                verdict="SAT"
                break
            if args.mode=="baseline": raise RuntimeError("invalid baseline SAT model")
            if args.mode in {"cycles","hybrid"}:
                for cycle in found:
                    cuts.add(cycle)
                    if args.dimacs_on_unsat is not None:
                        refinements.append({"cycle": cycle})
            if args.mode in {"states","hybrid"}:
                counts=Counter()
                for cycle in found:
                    zeros=ones=0
                    for v,u,_ in cycle:
                        zeros|=low[v]&~(1<<u)
                        ones|=high[v]&~(1<<u)
                    assert not zeros&ones
                    # All states extending the compatible required literals
                    # exhibit this cycle. Prefer states hitting many violations.
                    free=(1<<n)-1 ^ (zeros|ones)
                    sub=free
                    while True:
                        counts[ones|sub]+=1
                        if not sub: break
                        sub=(sub-1)&free
                if any(x in seen_states for x in counts): raise RuntimeError("model violates enforced state")
                for x,_ in counts.most_common(args.state_batch):
                    preorder_state(add_clause,variables,L,n,x,args.singleton and not args.symbolic)
                    seen_states.add(x)
                    if args.dimacs_on_unsat is not None:
                        refinements.append({"state": x})
        print(json.dumps({"verdict":verdict,"seconds":round(time.monotonic()-start,3),"models":models,
                          "states":len(seen_states),"cycle_cuts":len(cuts.used),**solver.accum_stats()}),flush=True)
    if verdict == "UNSAT" and args.dimacs_on_unsat is not None:
        cnf.to_file(args.dimacs_on_unsat)
        with args.dimacs_on_unsat.open("rb") as formula:
            sha256 = hashlib.file_digest(formula, "sha256").hexdigest()
        print(json.dumps({"dimacs": str(args.dimacs_on_unsat), "sha256": sha256,
                          "initial_states": sorted(initial), "refinements": refinements}), flush=True)
    return 0 if verdict in ("UNSAT","SAT") else 2


if __name__=="__main__":
    raise SystemExit(main())
