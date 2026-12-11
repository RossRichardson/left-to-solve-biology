"""Refute canonical AND-net face cubes with symbolic clamped witnesses.

Each line of output is a JSON object. Row and face ranges are inclusive.
The default uses face-specific units and reconstructs the solver per face.
All local cycle cuts are shared. --incremental also shares CDCL state.
"""
import argparse
from collections import Counter
import hashlib
from itertools import islice
import json
from pathlib import Path
import time

from bench import (Cuts, Solver, add_anchor_order, add_height_order, add_negative_closure,
                   add_short_cycles, build, canonical_cubes, check_witness, model_rows,
                   preorder_state, root_constraints, second_row_cases, signed_cycles,
                   symbolic_faces)
from expanded_zero import add_expanded_one, add_expanded_one_guards, add_expanded_zero
from sat_face_cases import add_negative_guards


def emit(**kwargs):
    print(json.dumps(kwargs), flush=True)


def violating_states(low, high, cycles):
    n = len(low)
    hits = Counter()
    for cycle in cycles:
        zeros = ones = 0
        for v, u, _ in cycle:
            zeros |= low[v] & ~(1 << u)
            ones |= high[v] & ~(1 << u)
        if zeros & ones:
            raise RuntimeError("cycle finder returned inconsistent requirements")
        free = ((1 << n) - 1) ^ (zeros | ones)
        sub = free
        while True:
            hits[ones | sub] += 1
            if sub == 0:
                break
            sub = (sub - 1) & free
    return hits


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("degree", type=int)
    p.add_argument("position", choices=("inside","outside"))
    p.add_argument("--row-start", type=int, default=0)
    p.add_argument("--row-end", type=int)
    p.add_argument("--face-start", type=int, default=0)
    p.add_argument("--face-end", type=int)
    p.add_argument("--fixed-faces", type=int, default=2)
    p.add_argument("--seconds", type=float, default=90)
    p.add_argument("--budget", type=int, default=500000)
    p.add_argument("--incremental", action="store_true")
    p.add_argument("--negative-guards", action="store_true")
    p.add_argument("--closure-only", action="store_true")
    p.add_argument("--expanded-zero", action="store_true")
    p.add_argument("--expanded-one", action="store_true")
    p.add_argument("--expanded-one-guards", action="store_true")
    output = p.add_mutually_exclusive_group()
    output.add_argument("--dimacs-on-success", type=Path)
    output.add_argument("--dimacs-only", type=Path)
    p.add_argument("--solver", default="cadical195")
    args = p.parse_args()
    n = args.n
    inside = args.position == "inside"
    rows = list(second_row_cases(n,args.degree,inside))
    end = len(rows)-1 if args.row_end is None else args.row_end
    if not 0 <= args.row_start <= end < len(rows):
        p.error(f"row bounds must lie in [0,{len(rows)-1}]")
    if args.face_start < 0 or (args.face_end is not None and args.face_start > args.face_end):
        p.error("invalid face bounds")
    if not 1 <= args.fixed_faces < n or args.budget < 1 or args.seconds <= 0:
        p.error("invalid fixed-face size or budget")
    start = time.monotonic()
    cnf,L,variables = build(n, True, 3, unary_duplicates=True, local=False, normalize_unary=True,
                            positive_order=False, fixed_face_size=0, disjoint_positive_descendants=True,
                            emit_outputs=not args.closure_only)
    symbolic_faces(cnf, variables, L, n, args.fixed_faces, singleton_reach=True)
    root_constraints(cnf, L, n, args.degree, inside)
    add_negative_closure(cnf, variables, L, n)
    if args.expanded_zero:
        add_expanded_zero(cnf, variables, n)
    if args.expanded_one:
        add_expanded_one(cnf, variables, n)
    if args.expanded_one_guards:
        add_expanded_one_guards(cnf, variables, L, n)
    if args.negative_guards:
        add_negative_guards(cnf, variables, L, n)
    add_short_cycles(cnf, variables, L, n, 4)
    heights = add_height_order(cnf, variables, L, n)
    cubes = [cube for cube in canonical_cubes(n,args.degree,rows,range(args.row_start,end+1),L,variables,
                                               height_order=heights)
             if cube[1] >= args.face_start and (args.face_end is None or cube[1] <= args.face_end)]
    if not cubes:
        p.error("no faces selected")
    add_anchor_order(cnf, variables, L, n, cubes)
    options = dict(vars(args))
    for key in ("dimacs_on_success", "dimacs_only"):
        if options[key] is not None:
            options[key] = str(options[key])
    emit(event="start", args=options, rows_total=len(rows), selected=len(cubes), clauses=len(cnf.clauses))
    solver = None
    # Refinements are independent of the root position, second row and face.
    # Persist the clause itself so that new solvers see every earlier cut.
    def persist(clause):
        cnf.append(clause)
        if solver is not None:
            solver.add_clause(clause)
    cuts = Cuts(persist,variables,L,n)
    states = set()
    defined_outputs = set()
    refinements = [] if args.dimacs_on_success is not None else None

    def add_state(state):
        if args.closure_only:
            # The exact all-negative closure supplies the global no-fixed
            # condition. Original row outputs are needed only for the anchor
            # and the one-coordinate flips used by this local graph.
            for x in (state, *(state ^ (1 << j) for j in range(n))):
                for i in range(n):
                    if (i, x) in defined_outputs:
                        continue
                    defined_outputs.add((i, x))
                    out = variables.id(("output", i, x))
                    mismatch = [L(i, j, 1 - (x >> j & 1)) for j in range(n) if i != j]
                    for literal in mismatch:
                        persist([-out, -literal])
                    persist([out, *mismatch])
        preorder_state(persist, variables, L, n, state)
        states.add(state)

    def prepare_cube(anchor, assumptions):
        if anchor not in states:
            add_state(anchor)
        for i in range(1, n):
            bit = variables.id(("symbolic bit", ((0,), (0,)), i))
            assumptions.append(bit if anchor >> i & 1 else -bit)

    def write_cubes(path):
        selectors = []
        for row, face, _anchor, assumptions in cubes:
            selector = variables.id(("canonical cube selector", row, face))
            selectors.append(selector)
            cnf.extend([-selector, literal] for literal in assumptions)
        cnf.append(selectors)
        cnf.to_file(path)
        with path.open("rb") as formula:
            sha256 = hashlib.file_digest(formula, "sha256").hexdigest()
        emit(event="dimacs", path=str(path), cases=len(cubes),
             clauses=len(cnf.clauses), sha256=sha256)

    if args.dimacs_only is not None:
        for _row, _face, anchor, assumptions in cubes:
            prepare_cube(anchor, assumptions)
        write_cubes(args.dimacs_only)
        return 0

    if args.incremental:
        solver = Solver(name=args.solver, bootstrap_with=cnf.clauses)
    totals = Counter()
    try:
        for row, face, anchor, assumptions in cubes:
            t0 = time.monotonic()
            prepare_cube(anchor, assumptions)
            if not args.incremental:
                solver = Solver(name=args.solver, bootstrap_with=cnf.clauses)
                for lit in assumptions:
                    solver.add_clause([lit])
            solve_assumptions = assumptions if args.incremental else []
            initial_conflicts = solver.accum_stats()["conflicts"]
            initial_cuts = len(cuts.used)
            verdict = "UNKNOWN"
            models = 0
            while time.monotonic() - t0 < args.seconds:
                remaining = args.budget - (solver.accum_stats()["conflicts"] - initial_conflicts)
                if remaining <= 0:
                    break
                solver.conf_budget(min(5000,remaining))
                result = solver.solve_limited(assumptions=solve_assumptions)
                if result is None:
                    continue
                if result is False:
                    verdict = "UNSAT"
                    break
                models += 1
                model = solver.get_model()
                low, high, adj = model_rows(model,n,L)
                found = list(islice(signed_cycles(adj,2,n),80))
                if not found:
                    check_witness(model,L,n)
                    emit(event="verified_witness", low=low, high=high, row=row,face=face,state=anchor)
                    verdict = "SAT"
                    break
                for cycle in found:
                    cuts.add(cycle)
                    if refinements is not None:
                        refinements.append({"cycle": cycle})
                hits = violating_states(low,high,found)
                if any(state in states for state in hits):
                    raise RuntimeError("candidate violates an enforced state")
                for state,_ in hits.most_common(4):
                    add_state(state)
                    if refinements is not None:
                        refinements.append({"state": state})
            totals[verdict] += 1
            emit(event="case",n=n,degree=args.degree,position=args.position,row=row,face=face,state=anchor,
                 result=verdict,seconds=round(time.monotonic()-t0,3),models=models,
                 conflicts=solver.accum_stats()["conflicts"]-initial_conflicts,
                 new_cuts=len(cuts.used)-initial_cuts,all_cuts=len(cuts.used),states=len(states))
            if not args.incremental:
                solver.delete()
                solver = None
            if verdict == "SAT":
                return 1
    finally:
        if solver is not None:
            solver.delete()
    if args.dimacs_on_success is not None and totals["UNSAT"] == len(cubes):
        emit(event="refinements", operations=refinements)
        write_cubes(args.dimacs_on_success)
    emit(event="end",results=dict(totals),expected=len(cubes),seconds=round(time.monotonic()-start,3))
    return 2 if totals["UNKNOWN"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
