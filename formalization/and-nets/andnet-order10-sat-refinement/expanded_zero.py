"""Propagate the expanded purely-negative equations at each clamped-zero witness."""
from itertools import permutations


def add_expanded_zero(cnf, variables, n):
    for root in range(n):
        bit={j:variables.id(("symbolic bit",((root,),(0,)),j)) for j in range(n) if j!=root}
        for target in range(n):
            if target!=root:
                descendant=variables.id(("global order",root,target))
                cnf.append([-descendant,-bit[target]])
            active_inhibitors=[]
            for j in bit:
                inhibitor=variables.id(("expanded negative",j,target))
                # The clamped row outputs 1. Other true rows also
                # must have every inhibitor in their positive ancestry off.
                active_gate=[] if target==root else [-bit[target]]
                cnf.append([*active_gate,-bit[j],-inhibitor])
                if target==root:
                    continue
                active=variables.id(("zero face active inhibitor",root,j,target))
                cnf.extend(([-active,bit[j]],[-active,inhibitor]))
                active_inhibitors.append(active)
            if target!=root:
                # Outside the positive descendants of the clamped row, the
                # positive DAG expansion is exact at this restricted fixed point.
                cnf.append([descendant,bit[target],*active_inhibitors])
        for j in bit:
            ancestor=variables.id(("global order",j,root))
            cut=variables.id(("symbolic singleton reach",((root,),(0,)),j))
            cnf.extend(([-ancestor,bit[j]],[-ancestor,-cut]))


def add_expanded_one(cnf, variables, n):
    for root in range(n):
        bit={j:variables.id(("symbolic bit",((root,),(1,)),j)) for j in range(n) if j!=root}
        for target in range(n):
            inhibitors=[]
            for j in range(n):
                edge=variables.id(("expanded negative",j,target))
                if j==root:
                    active=edge
                else:
                    active=variables.id(("one face active inhibitor",root,j,target))
                    cnf.extend(([-active,bit[j]],[-active,edge],[active,-bit[j],-edge]))
                inhibitors.append(active)
                if target!=root:
                    # A true row can evade an active expanded inhibitor only
                    # if the clamped-one root interrupts the inhibiting path.
                    descendant=variables.id(("global order",root,target))
                    into_root=variables.id(("expanded negative",j,root))
                    cnf.extend(([-bit[target],-active,descendant],[-bit[target],-active,into_root]))
            # A false output always has an active expanded inhibitor. Expand
            # backward from a failed conjunct along positive parents equal to
            # zero; no such parent can be the root, which has clamped bit one.
            gated=[] if target==root else [bit[target]]
            cnf.append([*gated,*inhibitors])


def add_expanded_one_guards(cnf, variables, literal, n):
    """An active inhibitor of a true row must be able to reach the clamp."""
    for root in range(n):
        bit = {i: variables.id(("symbolic bit", ((root,), (1,)), i))
               for i in range(n) if i != root}
        for head, target in permutations(bit, 2):
            to_target = variables.id(("global order", head, target))
            to_root = variables.id(("global order", head, root))
            for source in range(n):
                if source == head:
                    continue
                # A positive path from head to target that avoids the clamp
                # forces head true. Its negative input cannot then be true.
                clause = [-bit[target], -literal(head, source, 0), -to_target, to_root]
                if source != root and source != target:
                    clause.append(-bit[source])
                cnf.append(clause)
