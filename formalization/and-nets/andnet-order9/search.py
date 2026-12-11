"""Exact bounds on the minimum order of a Boolean and-net counterexample."""

import json
import time
from itertools import product
from functools import lru_cache


def bits(mask):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def ruet_upper_bound():
    """Definition-level check of the twelve-vertex double expansion."""
    n = 12
    positive = [0] * n
    negative = [0] * n
    for i in range(4):
        first, second = 4 + 2*i, 5 + 2*i
        positive[first] = (1 << i) | (1 << second)
        positive[second] = 1 << i
        negative[(i+1) % 4] |= 1 << first
        negative[(i+2) % 4] |= (1 << i) | (1 << second)

    values = []
    for x in range(1 << n):
        value = sum(1 << i for i, (p, q) in enumerate(zip(positive, negative))
                    if x & p == p and x & q == 0)
        if value == x:
            raise ArithmeticError(f"the upper-bound net has a fixed point at {x}")
        values.append(value)

    for x, fx in enumerate(values):
        adjacency = [[] for _ in range(n)]
        for source in range(n):
            difference = fx ^ values[x ^ (1 << source)]
            for target in bits(difference):
                flips_sign = ((fx >> target) ^ (x >> source)) & 1
                adjacency[source].append((target, flips_sign))
        for start in range(n):
            # Reachability on two copies of the local digraph tracks parity.
            seen = 1 << (2*start)
            stack = [(start, 0)]
            while stack:
                node, parity = stack.pop()
                for target, flips_sign in adjacency[node]:
                    next_parity = parity ^ flips_sign
                    if target == start and next_parity:
                        raise ArithmeticError(f"negative local cycle at state {x}")
                    flag = 1 << (2*target + next_parity)
                    if not seen & flag:
                        seen |= flag
                        stack.append((target, next_parity))
    return n


def make_tables(n):
    state_count = 1 << n
    universe = (1 << state_count) - 1
    x_masks = [sum(1 << state for state in range(state_count) if state & (1 << i))
               for i in range(n)]
    choices = []
    misses = []
    exclude_positive = []
    exclude_negative = []
    for target in range(n):
        others = tuple(i for i in range(n) if i != target)
        rows = []
        miss = [0] * state_count
        positive_exclusions = [[0] * state_count for _ in range(n)]
        negative_exclusions = [[0] * state_count for _ in range(n)]
        for literals in product((0, 1, -1), repeat=n-1):
            if not any(literals):
                continue
            p = q = 0
            truth = universe
            for source, literal in zip(others, literals):
                if literal == 1:
                    p |= 1 << source
                    truth &= x_masks[source]
                elif literal == -1:
                    q |= 1 << source
                    truth &= universe ^ x_masks[source]
            pos = [0] * n
            neg = [0] * n
            index_bit = 1 << len(rows)
            for source in bits(p):
                pos[source] = truth | (truth >> (1 << source))
                for state in bits(pos[source]):
                    positive_exclusions[source][state] |= index_bit
            for source in bits(q):
                neg[source] = truth | (truth << (1 << source))
                for state in bits(neg[source]):
                    negative_exclusions[source][state] |= index_bit
            wrong = truth ^ x_masks[target]
            for state in bits(wrong):
                miss[state] |= index_bit
            rows.append((p, q, universe ^ wrong, tuple(pos), tuple(neg)))
        choices.append(rows)
        misses.append(miss)
        exclude_positive.append(positive_exclusions)
        exclude_negative.append(negative_exclusions)
    return universe, choices, misses, exclude_positive, exclude_negative


def remove_options(domain, forbidden, states):
    while states:
        least = states & -states
        domain &= ~forbidden[least.bit_length()-1]
        if not domain:
            return 0
        states ^= least
    return domain


def ordered_within(mask, group):
    previous = 1
    for i in group:
        current = (mask >> i) & 1
        if current > previous:
            return False
        previous = current
    return True


def exclude_dimension(n, outgoing=True, normalize_unary=True, root_degrees=None):
    """Exclude minimal counterexamples of order n; see the proof in README.md."""
    start = time.monotonic()
    universe, rows, misses, no_pos, no_neg = make_tables(n)
    all_rows = (1 << len(rows[0])) - 1
    depends = [[0]*n for _ in range(n)]
    requires_positive = [[0]*n for _ in range(n)]
    unary = [[0]*n for _ in range(n)]
    requires_negative = [[0]*n for _ in range(n)]
    unary_rows = [0]*n
    negative_unary = [0]*n
    for i in range(n):
        for choice, (p, q, *_) in enumerate(rows[i]):
            flag = 1 << choice
            for j in bits(p | q):
                depends[i][j] |= flag
                if (p | q).bit_count() == 1:
                    unary[i][j] |= flag
                    unary_rows[i] |= flag
            for j in bits(p):
                requires_positive[i][j] |= flag
            for j in bits(q):
                requires_negative[i][j] |= flag
            if not p and q.bit_count() == 1:
                negative_unary[i] |= flag

    def cached_filter(forbidden):
        @lru_cache(maxsize=1024)
        def allowed(states):
            banned = 0
            for state in bits(states):
                banned |= forbidden[state]
            return all_rows ^ banned
        return allowed
    pos_allowed = [[cached_filter(a) for a in target] for target in no_pos]
    neg_allowed = [[cached_filter(a) for a in target] for target in no_neg]

    @lru_cache(maxsize=None)
    def canonical_group_rows(target, group):
        # In increasing vertex order the three literal ranks must occur in
        # the order positive, negative, absent. Adjacent pairs suffice.
        allowed = all_rows
        for i, j in zip(group, group[1:]):
            allowed &= ~(requires_positive[target][j] & ~requires_positive[target][i])
            allowed &= ~(requires_negative[target][j] & ~depends[target][i])
        return allowed

    nodes = 0
    tails = 0
    all_vertices = (1 << n) - 1

    half = [sum(1 << x for x in range(1 << n) if x & (1 << i)) for i in range(n)]
    def make_witness_cache(target, wrong=False):
        @lru_cache(maxsize=2048)
        def possible(states):
            # Return rows whose agreement (or disagreement) occurs at least once.
            all_miss = all_rows
            for state in bits(states):
                all_miss &= (~misses[target][state] if wrong else misses[target][state])
                if not all_miss:
                    break
            return all_rows ^ all_miss
        return possible
    has_witness = [make_witness_cache(target) for target in range(n)]

    has_disagreement = [make_witness_cache(target, True) for target in range(n)]

    def sole_witnesses(remaining, alive, domains, witnesses):
        # On each side of each clamped coordinate i, a counterexample must
        # have a state agreeing on every row other than i, and disagreeing on i.
        # witnesses retains both sides for each row already selected.
        for target in remaining:
            domain = domains[target]
            agree = has_witness[target]
            for states in witnesses:
                domain &= agree(states)
                if not domain:
                    return False
            wrong = has_disagreement[target]
            domain &= wrong(alive & half[target]) & wrong(alive & ~half[target])
            if not domain:
                return False
            domains[target] = domain
        return True

    def propagate_outgoing(remaining, domains, negative, positive, chosen_unary):
        """Apply the necessary negative-outgoing and unary-positive constraints."""
        changed = False
        requirements = (
            (all_vertices & ~negative, requires_negative),
            (chosen_unary & ~positive, requires_positive),
        )
        for missing, required in requirements:
            for source in bits(missing):
                support = None
                for target in remaining:
                    allowed = domains[target] & required[target][source]
                    if not allowed:
                        continue
                    if support is not None:
                        break
                    support = target, allowed
                else:
                    if support is None:
                        return None
                    target, allowed = support
                    if domains[target] != allowed:
                        domains[target] = allowed
                        changed = True
        # An unassigned row may not become unary unless its vertex has a
        # positive outgoing edge in either a fixed row or some remaining row.
        for source in remaining:
            unary_options = domains[source] & unary_rows[source]
            if not unary_options or positive & (1 << source):
                continue
            if all(not (domains[target] & requires_positive[target][source])
                   for target in remaining):
                domains[source] ^= unary_options
                if not domains[source]:
                    return None
                changed = True
        return changed

    def descend(vertex, choice, remaining, alive, domains, pos, neg, global_pos, outgoing_state,
                groups=None, extra=0):
        p_mask, n_mask, agrees, add_pos, add_neg = rows[vertex][choice]
        wrong_here = alive & ~agrees
        witnesses = tuple(states & agrees for states in outgoing_state[3]) + (
            wrong_here & half[vertex], wrong_here & ~half[vertex])
        if not all(witnesses):
            return
        alive &= agrees
        selected_pos, selected_neg = pos[vertex], neg[vertex]
        destinations = [(w, p, q) for w, (p, q) in enumerate(zip(selected_pos, selected_neg)) if p or q]
        active_inputs = [(j, p, q) for j, (p, q) in enumerate(zip(add_pos, add_neg))
                         if (p or q) and j not in remaining]

        explicit_inputs = p_mask | n_mask
        vertex_flag = 1 << vertex
        reach_new = vertex_flag | global_pos[vertex]
        one_parent = (explicit_inputs & (explicit_inputs-1)) == 0
        negative, positive, chosen_unary = outgoing_state[:3]
        next_outgoing = (negative | n_mask, positive | p_mask,
                         chosen_unary | (vertex_flag if one_parent else 0), witnesses)
        new_global = global_pos[:]
        new_pos, new_neg, new_domains = pos[:], neg[:], domains[:]
        for u in remaining:
            domain = domains[u]
            source_flag = 1 << u
            if explicit_inputs & source_flag:
                domain &= ~(depends[u][vertex] if one_parent else unary[u][vertex])
            if (global_pos[u] | source_flag) & p_mask:
                added = reach_new & ~global_pos[u]
                for w in bits(added):
                    domain &= ~requires_positive[u][w]
                new_global[u] |= reach_new
            if not domain:
                return
            new_domains[u] = domain
            from_pos, from_neg = pos[u], neg[u]
            p, q = add_pos[u], add_neg[u]
            for j, a, b in active_inputs:
                p |= (a & from_pos[j]) | (b & from_neg[j])
                q |= (a & from_neg[j]) | (b & from_pos[j])
            if not (p or q):
                continue
            domain = (domain & neg_allowed[u][vertex](p))
            domain = (domain & pos_allowed[u][vertex](q)) if domain else 0
            if not domain:
                return
            positive, negative = from_pos[:], from_neg[:]
            positive[vertex], negative[vertex] = p, q
            for w, a, b in destinations:
                new_p = ((p & a) | (q & b)) & ~from_pos[w]
                new_q = ((p & b) | (q & a)) & ~from_neg[w]
                if new_p:
                    domain = (domain & neg_allowed[u][w](new_p))
                    if not domain:
                        return
                    positive[w] |= new_p
                if new_q:
                    domain = (domain & pos_allowed[u][w](new_q))
                    if not domain:
                        return
                    negative[w] |= new_q
            new_pos[u], new_neg[u], new_domains[u] = positive, negative, domain
        if extra and len(remaining) > 2:
            refined = []
            for members in groups:
                for mask in (p_mask,n_mask,~explicit_inputs):
                    group = tuple(i for i in members if i != vertex and mask & (1 << i))
                    if group:
                        refined.append(group)
            symmetric_branch(tuple(refined), remaining, alive, new_domains, new_pos,
                             new_neg, new_global, next_outgoing, extra-1)
        else:
            search(remaining, alive, new_domains, new_pos, new_neg, new_global, next_outgoing)


    def extending_paths(source, target, option, pos, neg):
        _, _, _, edges_p, edges_n = rows[target][option]
        from_p, from_n = pos[source], neg[source]
        p, q = edges_p[source], edges_n[source]
        for j in range(n):
            ep, en = edges_p[j], edges_n[j]
            if ep:
                p |= ep & from_p[j]
                q |= ep & from_n[j]
            if en:
                p |= en & from_n[j]
                q |= en & from_p[j]
        return p, q

    def finish_two(v, u, alive, domains, pos, neg, outgoing_state):
        nonlocal tails
        return_paths = {}
        domain = domains[u]
        wrong_u = misses[u]
        negative, positive, chosen_unary = outgoing_state[:3]
        for option in bits(domains[v]):
            covers = domain
            pv, nv, agrees, _, _ = rows[v][option]
            unary_v = (1 << v) if (pv | nv).bit_count() == 1 else 0
            if outgoing:
                for source in bits(all_vertices & ~(negative | nv)):
                    covers &= requires_negative[u][source]
                for source in bits((chosen_unary | unary_v) & ~(positive | pv)):
                    covers &= requires_positive[u][source]
                if not (positive | pv) & (1 << u):
                    covers &= ~unary_rows[u]
                if not covers:
                    continue
            states = alive & agrees
            while states:
                bit = states & -states
                covers &= wrong_u[bit.bit_length()-1]
                if not covers:
                    break
                states ^= bit
            if not covers:
                continue
            tails += 1
            p, q = extending_paths(u,v,option,pos,neg)
            for other in bits(covers):
                back = return_paths.get(other)
                if back is None:
                    back = extending_paths(v,u,other,pos,neg)
                    return_paths[other] = back
                r, s = back
                if not (p & s or q & r):
                    raise ArithmeticError(f"a minimal counterexample survived at order {n}")

    def branch(vertex, mask, remaining, alive, domains, pos, neg, global_pos, outgoing_state):
        rest = tuple(i for i in remaining if i != vertex)
        for option in bits(mask):
            descend(vertex, option, rest, alive, domains, pos, neg, global_pos, outgoing_state)

    def symmetric_branch(groups, remaining, alive, domains, pos, neg, global_pos, outgoing_state, extra):
        if not sole_witnesses(remaining, alive, domains, outgoing_state[3]):
            return
        # A state constant on each group is fixed by all surviving relabelings.
        masks = tuple(sum(1 << i for i in group) for group in groups)
        best = None
        for state in bits(alive):
            if any(state & mask not in (0,mask) for mask in masks):
                continue
            count = sum((domains[group[0]] & misses[group[0]][state]).bit_count()
                        for group in groups)
            if not count:
                return
            if best is None or count < best[0]:
                best = count,state
        if best is None:
            search(remaining,alive,domains,pos,neg,global_pos,outgoing_state)
            return
        _, state = best
        options = domains[:]
        for group in groups:
            v = group[0]
            selected = options[v] & misses[v][state]
            rest = tuple(i for i in remaining if i != v)
            remainder = tuple(tuple(i for i in g if i != v) for g in groups)
            for g in remainder:
                selected &= canonical_group_rows(v, g)
            for choice in bits(selected):
                descend(v,choice,rest,alive,options,pos,neg,global_pos,outgoing_state,groups,extra)
            for i in group:
                options[i] &= ~misses[i][state]
            if any(not options[i] for i in group):
                return

    def search(remaining, alive, domains, pos, neg, global_pos, outgoing_state):
        nonlocal nodes
        nodes += 1
        if n == 9 and nodes % 250_000 == 0:
            print(f"progress n=9: {nodes} nodes, {tails} tails, {time.monotonic()-start:.2f}s", flush=True)
        if not sole_witnesses(remaining, alive, domains, outgoing_state[3]):
            return
        changed = True
        while changed:
            changed = False
            if outgoing:
                changed = propagate_outgoing(remaining, domains, *outgoing_state[:3])
                if changed is None:
                    return
            states = alive
            while states:
                least = states & -states
                state = least.bit_length()-1
                states ^= least
                single = -1
                for i in remaining:
                    if domains[i] & misses[i][state]:
                        if single != -1:
                            break
                        single = i
                else:
                    if single == -1:
                        return
                    restricted = domains[single] & misses[single][state]
                    if restricted != domains[single]:
                        domains[single] = restricted
                        changed = True

        vertex = min(remaining, key=lambda i: domains[i].bit_count())
        if len(remaining) == 2:
            other = next(i for i in remaining if i != vertex)
            finish_two(vertex,other,alive,domains,pos,neg,outgoing_state)
            return
        score = domains[vertex].bit_count()
        split = -1
        for state in bits(alive) if score > 1 else ():
            total = 0
            for i in remaining:
                total += (domains[i] & misses[i][state]).bit_count()
                if total >= score:
                    break
            if total < score:
                split, score = state, total
                if score <= 2:
                    break
        if split < 0:
            branch(vertex, domains[vertex], remaining, alive, domains, pos, neg, global_pos, outgoing_state)
        else:
            for i in sorted(remaining, key=lambda v: (domains[v] & misses[v][split]).bit_count()):
                branch(i, domains[i] & misses[i][split], remaining, alive, domains, pos, neg, global_pos, outgoing_state)
                domains[i] &= ~misses[i][split]
                if not domains[i]:
                    break

    for k in (root_degrees if root_degrees is not None else range(2 if normalize_unary else 1, n)):
        negative_mask = (1 << (k+1)) - 2
        first = next(row for row in rows[0] if row[:2] == (0, negative_mask))
        alive, local_neg = first[2], first[4]
        pos = [[0]*n for _ in range(n)]
        neg = [[0]*n for _ in range(n)]
        domains = [all_rows] * n
        global_pos = [0] * n
        outgoing_state = (negative_mask, 0, int(k == 1), ((universe ^ alive) & half[0], (universe ^ alive) & ~half[0]))
        for i in range(1, n):
            neg[i][0] = local_neg[i]
            small = sum(1 << j for j, (p, q, *_) in enumerate(rows[i])
                        if p == 0 and q.bit_count() < k)
            allowed = all_rows & ~small
            if normalize_unary:
                allowed &= ~negative_unary[i]
            domains[i] = remove_options(allowed, no_pos[i][0], local_neg[i])
            if negative_mask & (1 << i):
                domains[i] &= ~(depends[i][0] if k == 1 else unary[i][0])

        # The second root vertex must disagree at state 1. It lies either
        # inside the first row's negative inputs or in their complement.
        if n == 2:
            if domains[1] & misses[1][1]:
                raise ArithmeticError("a two-vertex counterexample survived")
            continue
        if n == 3:
            search((1,2), alive, domains, pos, neg, global_pos, outgoing_state)
            continue
        remaining = tuple(range(1, n))
        inside = tuple(range(1, k+1))
        outside = tuple(range(k+1, n))
        for group_index, group in enumerate((inside, outside)):
            if not group:
                continue
            fixed = group[0]
            case_domains = domains[:]
            if group_index == 1:
                for i in inside:
                    case_domains[i] &= ~misses[i][1]
            if any(not case_domains[i] for i in remaining):
                continue
            rest_group = group[1:]
            other = outside if group_index == 0 else inside
            mask = case_domains[fixed] & misses[fixed][1]
            for option in bits(mask):
                q = rows[fixed][option][1]
                if ordered_within(q, rest_group) and ordered_within(q, other):
                    children = tuple(i for i in remaining if i != fixed)
                    descend(fixed, option, children, alive, case_domains, pos, neg, global_pos,
                            outgoing_state, (inside,outside), 3)
        print(f"order {n}, root degree {k}: {nodes} internal nodes, {tails} tail tests, "
              f"{time.monotonic() - start:.2f}s", flush=True)


def main():
    import argparse
    parser = argparse.ArgumentParser(description="Check specified order-nine root degrees.")
    parser.add_argument("degrees", type=int, nargs="+", choices=range(2, 9))
    options = parser.parse_args()
    exclude_dimension(9, root_degrees=options.degrees)


if __name__ == "__main__":
    main()
