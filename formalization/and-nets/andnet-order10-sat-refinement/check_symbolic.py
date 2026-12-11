"""Compare the symbolic clamped-face encoding with every 3-vertex AND network."""
from itertools import combinations, product

from bench import Solver, symbolic_faces
from dimacs import CNF, IDPool
from pair_reach import add_pair_reach


def all_cases(n):
    edges = [(i,j) for i in range(n) for j in range(n) if i != j]
    states = range(1 << n)
    for signs in product((-1,0,1),repeat=len(edges)):
        rows = [[] for _ in range(n)]
        for (i,j),sign in zip(edges,signs):
            if sign != -1:
                rows[i].append((j,sign))
        outputs = [sum(1 << i for i in range(n)
                       if all(((x >> j) & 1) == s for j,s in rows[i])) for x in states]
        active = [[(source,target) for source,target in edges
                   if ((outputs[x] ^ outputs[x ^ (1 << source)]) >> target) & 1] for x in states]
        yield signs,outputs,active


def cycles_through(active, root):
    reached = {root}
    while True:
        adjacent = {j for i,j in active if i in reached}
        if root in adjacent:
            return True
        if adjacent <= reached:
            return False
        reached |= adjacent


def main():
    n = 3
    networks = list(all_cases(n))
    checks = 0
    allowed, denied = 0,0
    reach_exclusions = 0
    for size in (1,2):
        for clamped in combinations(range(n),size):
            mask = sum(1 << i for i in clamped)
            for values in product((0,1),repeat=size):
                pattern = sum(b << i for i,b in zip(clamped,values))
                for reach in (False,True):
                    cnf, pool = CNF(), IDPool()
                    def literal(i,j,b):
                        return pool.id(("literal",i,j,b))
                    symbolic_faces(cnf,pool,literal,n,size,singleton_reach=reach,only_face=(clamped,values))
                    if size == 2 and reach:
                        add_pair_reach(cnf,pool,literal,n,only_face=(clamped,values))
                    edges = [(i,j) for i in range(n) for j in range(n) if i != j]
                    with Solver(name="cadical195",bootstrap_with=cnf.clauses) as solver:
                        for signs,outputs,active in networks:
                            compatible = [x for x,z in enumerate(outputs)
                                          if x & mask == pattern and x != z and not (x ^ z) & ~mask]
                            def has_odd_cycle(x):
                                wrong = {j for j in clamped if (x ^ outputs[x]) >> j & 1}
                                for root in wrong:
                                    ignore = wrong - {root}
                                    arcs = [(u,v) for u,v in active[x] if u not in ignore and v not in ignore]
                                    if cycles_through(arcs,root):
                                        return True
                                return False
                            expected = any(not reach or not has_odd_cycle(x) for x in compatible)
                            units = [literal(i,j,b) * (1 if b==sign else -1)
                                     for (i,j),sign in zip(edges,signs) for b in (0,1)]
                            actual = solver.solve(assumptions=units)
                            if actual != expected:
                                raise RuntimeError((clamped,values,reach,signs,actual,expected))
                            checks += 1
                            allowed += expected
                            denied += not expected
                            reach_exclusions += bool(reach and compatible and not expected)
    print(f"{checks} comparisons passed over {len(networks)} networks, "
          f"{allowed} SAT, {denied} UNSAT, {reach_exclusions} exclusions by singleton/pair reachability.")


if __name__ == "__main__":
    main()
