"""Exhaustively compare structural cycle cuts to direct four-bit evaluation."""
from itertools import product

from bench import Cuts,Solver
from dimacs import CNF,IDPool


def main():
    n=4
    checked=0
    active=0
    absent=0
    for m in (2,3,4):
        pool=IDPool()
        def L(i,j,b):
            return pool.id(("input",i,j,b))
        cnf=CNF()
        cycle=tuple((i,(i-1)%m, int(i!=0)) for i in range(m))
        cuts=Cuts(cnf.append,pool,L,n)
        cuts.add(cycle)
        others=[(i,j) for i,parent,_ in cycle for j in range(n) if j!=i and j!=parent]
        with Solver(name="cadical195",bootstrap_with=cnf.clauses) as solver:
            for roles in product((-1,0,1),repeat=len(others)):
                units=[L(i,j,b)*(1 if role==b else -1) for role,(i,j) in zip(roles,others) for b in (0,1)]
                fixed=[L(i,j,b) for i,j,b in cycle]
                jointly_active=any(all(role<0 or role==x>>j&1 for role,(_,j) in zip(roles,others)) for x in range(1<<n))
                if solver.solve(assumptions=units+fixed) != (not jointly_active):
                    raise AssertionError((cycle,roles,jointly_active))
                for k in range(m):
                    missing=list(fixed)
                    missing[k]*=-1
                    if not solver.solve(assumptions=units+missing):
                        raise AssertionError((cycle,roles,k))
                    absent+=1
                checked+=1
                active+=jointly_active
    print(f"{checked} signed cycle contexts, {active} jointly active, {absent} absent-edge checks passed.")


if __name__ == "__main__":
    main()
