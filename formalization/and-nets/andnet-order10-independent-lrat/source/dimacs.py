"""Deterministic DIMACS generation using only the Python standard library."""


class IDPool:
    def __init__(self):
        self.variables = {}

    def id(self, name):
        return self.variables.setdefault(name, len(self.variables) + 1)


class CNF:
    def __init__(self):
        self.clauses = []
        self.nv = 0

    def append(self, clause):
        literals = list(clause)
        self.clauses.append(literals)
        self.nv = max(self.nv, max(map(abs, literals), default=0))

    def extend(self, clauses):
        for clause in clauses:
            self.append(clause)

    def to_file(self, path, units=()):
        variable_bound = max(self.nv, max(map(abs, units), default=0))
        with open(path, "w", encoding="ascii", newline="\n") as stream:
            print(f"p cnf {variable_bound} {len(self.clauses) + len(units)}", file=stream)
            for clause in self.clauses:
                print(*clause, 0, file=stream)
            for literal in units:
                print(literal, 0, file=stream)
