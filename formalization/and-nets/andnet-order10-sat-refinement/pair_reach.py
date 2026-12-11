"""Odd-cycle obstructions at a symbolic clamped pair's fixed point."""
from itertools import combinations, product


def add_pair_reach(cnf, variables, L, n, only_face=None):
    for clamped in combinations(range(n),2):
        for values in product((0,1),repeat=2):
            key=(clamped,values)
            if only_face is not None and key != only_face:
                continue
            fixed=dict(zip(clamped,values))
            mismatch = {j:variables.id(("clamped output",key,j)) * (-1 if fixed[j] else 1)
                        for j in clamped}
            for root in clamped:
                other = next(j for j in clamped if j != root)
                cut = [variables.id(("pair reach",key,root,i)) for i in range(n)]
                cnf.append([-mismatch[root],cut[root]])
                for i in range(n):
                    for j in range(n):
                        if j == i:
                            continue
                        # Remove the other clamped vertex iff it also disagrees.
                        escape = [mismatch[other]] if other in (j,i) else []
                        blockers = [
                            L(i,k,1-fixed[k]) if k in fixed
                            else variables.id(("symbolic violated input",key,i,k))
                            for k in range(n) if k not in (i,j)
                        ]
                        target = [] if i == root else [cut[i]]
                        for sign in (0,1):
                            cnf.append([-cut[j],*target,*escape,-L(i,j,sign),*blockers])
