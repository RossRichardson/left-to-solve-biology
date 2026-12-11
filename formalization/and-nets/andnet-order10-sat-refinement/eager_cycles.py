"""Share compatibility tests across signings of a geometric local cycle."""
from itertools import combinations,permutations,product
from bench import Cuts


def add_eager(cnf, variables, L, n, degree, second_case, anchor, max_length):
    second, neg, pos, _ = second_case
    known={0:{j:0 for j in range(1,degree+1)},second:{j:0 for j in neg}}
    if pos:
        known[second][0]=1
    signs={}
    for i,j in permutations(range(n),2):
        if i in known:
            signs[i,j]=(known[i][j],) if j in known[i] else ()
        elif anchor>>i&1:  # A true row has every selected input satisfied here.
            signs[i,j]=(anchor>>j&1,)
        else:
            signs[i,j]=(0,1)
    cuts=Cuts(cnf.append,variables,L,n)
    for m in range(5,max_length+1):
        for start,*others in combinations(range(n),m):
            for rest in permutations(others):
                circle=(start,*rest)
                edges=[(v,circle[k-1]) for k,v in enumerate(circle)]
                allowed=[signs[edge] for edge in edges]
                if not all(allowed):
                    continue
                both={}
                conflict=False
                for v,u in edges:
                    for j,bit in known.get(v,{}).items():
                        if j!=u and both.setdefault(j,bit)!=bit:
                            conflict=True
                if conflict: continue
                signings=[p for p in product(*allowed) if p.count(0)>=3 and p.count(0)%2]
                if not signings: continue
                blocks=[cuts.block(a,ua,b,ub) for k,(a,ua) in enumerate(edges) for b,ub in edges[:k]]
                clash=variables.id(("eager cycle clash",circle))
                cnf.append([-clash,*blocks])
                for chosen in signings:
                    cnf.append([clash,*[-L(*edge,bit) for edge,bit in zip(edges,chosen)]])
