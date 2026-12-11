"""Refine positive height ties by signatures relative to two fixed vertices."""
from itertools import combinations


def tie_order(cnf, variables, L, n, refined, include_witness=True):
    second, _, _, blocks = refined
    def signature(i):
        bits=[L(i,source,sign) for source in (0,second) for sign in (1,0)]
        if include_witness:
            bits.extend(variables.id(("symbolic bit",((j,),(value,)),i))
                        for j,value in ((0,1),(second,0),(second,1)))
        return bits
    for groups in blocks:
        for group in groups:
            for a,b in zip(group, group[1:]):
                # Heights are already constrained nondecreasing in this group.
                # A strictly increasing pair is exempt from the signature order.
                exceptions=[]
                for depth in range(1,n):
                    proof=variables.id(("tie order increase",a,b,depth))
                    ha=variables.id(("positive height",a,depth))
                    hb=variables.id(("positive height",b,depth))
                    cnf.extend(([-proof,-ha],[-proof,hb]))
                    exceptions.append(proof)
                for level,(left,right) in enumerate(zip(signature(a),signature(b))):
                    cnf.append([*exceptions,left,-right])
                    # An unequal earlier bit exempts all later bits.
                    different=variables.id(("tie order different",second,a,b,level))
                    cnf.extend(([-different,left,right],[-different,-left,-right]))
                    exceptions.append(different)
