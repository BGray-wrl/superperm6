#!/usr/bin/env python3
"""Exact SAT formulation for shortest superpermutations.

The formulation is a weighted Hamiltonian-path model on all n! permutations.
It is intended for proof-producing lower-bound runs, not merely heuristic
construction.  A dummy vertex turns a path into a cycle cover.  Connectivity
is enforced by deterministic incoming subtour-elimination cuts, each of which
is independently validated before use.

Typical small-instance audit:

  python3 exact_path_sat.py solve --n 5 --bound 152 --work exact-n5-b152 \
      --proof exact-n5-b152/final.lrat
  python3 exact_path_sat.py solve --n 5 --bound 153 --work exact-n5-b153

For the requested n=6 lower-bound test, replace --bound by the candidate
length L-1.  The output CNF plus the text LRAT file is a standard independently
checkable UNSAT artifact.  The cuts.json file is part of the certificate; this
program validates every subtour vertex set before reconstructing its clause.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
import subprocess
import sys
import time


DUMMY = -1


def permutations(n):
    return list(itertools.permutations(range(1, n + 1)))


def append_cost(a, b):
    """Number of symbols appended when b follows a with maximum overlap."""
    n = len(a)
    for overlap in range(n - 1, 0, -1):
        if a[n - overlap:] == b[:overlap]:
            return n - overlap
    return n


def append_path_word(perms, order):
    word = list(perms[order[0]])
    for u, v in zip(order, order[1:]):
        d = append_cost(perms[u], perms[v])
        word.extend(perms[v][-d:])
    return "".join(str(x) for x in word)


def verify_word(n, word):
    wanted = {"".join(map(str, p)) for p in permutations(n)}
    seen = {word[i:i + n] for i in range(len(word) - n + 1)}
    missing = sorted(wanted - seen)
    return not missing, missing


class CNFWriter:
    """Streaming DIMACS writer with a fixed-width header patched on close."""

    HEADER_WIDTH = 24

    def __init__(self, path):
        self.path = pathlib.Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.file = self.path.open("w+")
        self.file.write(self._header(0, 0))
        self.variables = 0
        self.clauses = 0

    @classmethod
    def _header(cls, variables, clauses):
        return "p cnf {0:{2}d} {1:{2}d}\n".format(
            variables, clauses, cls.HEADER_WIDTH)

    def new_var(self):
        self.variables += 1
        return self.variables

    def new_vars(self, count):
        return [self.new_var() for _ in range(count)]

    def clause(self, literals):
        self.file.write(" ".join(map(str, literals)))
        self.file.write(" 0\n")
        self.clauses += 1

    def comment(self, text):
        self.file.write("c " + text.replace("\n", " ") + "\n")

    def close(self):
        self.file.flush()
        self.file.seek(0)
        self.file.write(self._header(self.variables, self.clauses))
        self.file.close()


def exactly_one(writer, literals):
    """ALO plus Sinz's sequential at-most-one encoding."""
    literals = list(literals)
    if not literals:
        writer.clause([])
        return
    writer.clause(literals)
    if len(literals) == 1:
        return
    if len(literals) == 2:
        writer.clause([-literals[0], -literals[1]])
        return
    seq = writer.new_vars(len(literals) - 1)
    for i in range(len(literals) - 1):
        writer.clause([-literals[i], seq[i]])
    for i in range(1, len(literals) - 1):
        writer.clause([-seq[i - 1], seq[i]])
    for i in range(1, len(literals)):
        writer.clause([-literals[i], -seq[i - 1]])


class Layout:
    """Variables representing selected edges and discounted penalty classes."""

    def __init__(self, writer, n, perms):
        self.n = n
        self.perms = perms
        self.N = len(perms)
        self.edge = [[0] * self.N for _ in range(self.N)]
        self.end = [0] * self.N

        # The start is fixed to permutation 0 = (1,2,...,n).  Hence no real
        # edge enters 0, and 0 cannot also be the endpoint when N > 1.
        for u in range(self.N):
            for v in range(1, self.N):
                if u != v:
                    self.edge[u][v] = writer.new_var()
            if u != 0:
                self.end[u] = writer.new_var()
        self.edge_max = writer.variables
        assert self.edge_max == self.N * (self.N - 1)
        # kind: 0=cost-one rotation, 1=endpoint, d=edge of append cost d.
        self.kind = [writer.new_vars(n + 1) for _ in range(self.N)]
        # One selected break in every rotation class is designated free.  This
        # discounts the unavoidable (n-1)!-1 overlap penalty from the DP.
        self.free = writer.new_vars(self.N)
        self.adjusted = [writer.new_vars(n) for _ in range(self.N)]

    def outgoing(self, u):
        result = [x for x in self.edge[u] if x]
        if self.end[u]:
            result.append(self.end[u])
        return result

    def edge_var(self, u, v):
        if v == DUMMY:
            return self.end[u]
        return self.edge[u][v]


def rotation_cycles(perms, exclude_start=False):
    """The orbits of the unique cost-one (left-rotation) edges."""
    index = {p: i for i, p in enumerate(perms)}
    unseen = set(range(len(perms)))
    cycles = []
    while unseen:
        u = min(unseen)
        p = perms[u]
        cycle = []
        for k in range(len(p)):
            v = index[p[k:] + p[:k]]
            cycle.append(v)
            unseen.discard(v)
        if not exclude_start or 0 not in cycle:
            cycles.append(canonical_cycle(cycle))
    return cycles


def canonical_cycle(cycle):
    k = min(range(len(cycle)), key=lambda i: cycle[i])
    return tuple(cycle[k:] + cycle[:k])


def validate_cycle(layout, cycle):
    if not isinstance(cycle, (list, tuple)) or len(cycle) < 2:
        raise ValueError("a cut must contain at least two vertices")
    if len(set(cycle)) != len(cycle):
        raise ValueError("a cut cycle repeats a vertex: %r" % (cycle,))
    if any(not isinstance(v, int) or v < 0 or v >= layout.N for v in cycle):
        raise ValueError("cut vertex outside [0,n!-1]: %r" % (cycle,))
    if 0 in cycle:
        raise ValueError("a real cycle cannot contain the normalized start")
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        if not layout.edge_var(u, v):
            raise ValueError("cut uses a forbidden edge %d -> %d" % (u, v))


def validate_subset(layout, subset):
    if not isinstance(subset, (list, tuple)) or len(subset) < 2:
        raise ValueError("a subtour set must contain at least two vertices")
    if list(subset) != sorted(set(subset)):
        raise ValueError("a subtour set must be sorted and duplicate-free")
    if any(not isinstance(v, int) or v < 0 or v >= layout.N for v in subset):
        raise ValueError("subtour vertex outside [0,n!-1]: %r" % (subset,))
    if 0 in subset:
        raise ValueError("a subtour set cannot contain the normalized start")


def incoming_cut(layout, subset):
    """At least one selected edge must enter subset from its complement."""
    validate_subset(layout, list(subset))
    inside = set(subset)
    return [layout.edge[u][v]
            for u in range(layout.N) if u not in inside
            for v in subset]


def load_dynamic_subsets(path):
    path = pathlib.Path(path)
    if not path.exists():
        return []
    data = json.loads(path.read_text())
    if data.get("format") != "incoming-subtour-cuts-v2":
        raise ValueError("unrecognized cuts format in %s" % path)
    return [tuple(c) for c in data.get("subsets", [])]


def save_dynamic_subsets(path, n, subsets):
    path = pathlib.Path(path)
    payload = {
        "format": "incoming-subtour-cuts-v2",
        "n": n,
        "subsets": [list(c) for c in sorted(set(subsets))],
    }
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def add_rank_connectivity(writer, layout):
    """Enforce one Hamiltonian component with binary consecutive ranks.

    Every selected real edge u->v forces rank(v)=rank(u)+1 modulo 2^k,
    where 2^k > n!.  The fixed start has rank zero and the selected endpoint
    has rank n!-1.  Consequently its component contains exactly n! vertices,
    so no subtour can remain.  This is larger than lazy SECs but yields one
    static CNF whose LRAT certificate needs no separation transcript.
    """
    N = layout.N
    bits = (N - 1).bit_length()
    rank = [writer.new_vars(bits) for _ in range(N)]
    incremented = [writer.new_vars(bits) for _ in range(N)]
    carry = [writer.new_vars(max(0, bits - 1)) for _ in range(N)]

    # rank(identity) = 0.
    for bit in rank[0]:
        writer.clause([-bit])

    for u in range(N):
        # incremented bit 0 is NOT rank bit 0.
        writer.clause([rank[u][0], incremented[u][0]])
        writer.clause([-rank[u][0], -incremented[u][0]])
        if bits == 1:
            continue

        # carry into bit 1 equals rank bit 0.
        writer.clause([-carry[u][0], rank[u][0]])
        writer.clause([carry[u][0], -rank[u][0]])
        for b in range(2, bits):
            # carry[b-1] <-> carry[b-2] AND rank[b-1].
            out = carry[u][b - 1]
            left = carry[u][b - 2]
            right = rank[u][b - 1]
            writer.clause([-out, left])
            writer.clause([-out, right])
            writer.clause([-left, -right, out])

        for b in range(1, bits):
            # incremented[b] <-> rank[b] XOR carry[b-1].
            a = rank[u][b]
            c = carry[u][b - 1]
            y = incremented[u][b]
            writer.clause([-a, -c, -y])
            writer.clause([a, c, -y])
            writer.clause([a, -c, y])
            writer.clause([-a, c, y])

    # Conditional equality on every selectable real edge.
    for u in range(N):
        for v in range(1, N):
            edge = layout.edge[u][v]
            if not edge:
                continue
            for b in range(bits):
                writer.clause([-edge, -incremented[u][b], rank[v][b]])
                writer.clause([-edge, incremented[u][b], -rank[v][b]])

    # The unique endpoint is at position N-1.  Since ranks increment from the
    # normalized start, this directly forces its path component to have N
    # vertices (there is no wrap because 2^bits > N-1).
    final = N - 1
    for u in range(1, N):
        edge = layout.end[u]
        for b in range(bits):
            writer.clause([-edge, rank[u][b] if (final >> b) & 1
                           else -rank[u][b]])
    return bits


def generate_cnf(n, bound, cnf_path, cuts_path=None, connectivity="cuts"):
    perms = permutations(n)
    N = len(perms)
    base = n + N - 1
    classes = rotation_cycles(perms)
    unavoidable = len(classes) - 1
    discounted_base = base + unavoidable
    cap = bound - discounted_base
    if bound < base:
        raise ValueError("bound %d is below trivial base %d" % (bound, base))

    writer = CNFWriter(cnf_path)
    writer.comment("exact superpermutation path model n=%d bound=%d" % (n, bound))
    writer.comment("edge-base=%d unavoidable-penalty=%d discounted-cap=%d" %
                   (base, unavoidable, cap))
    layout = Layout(writer, n, perms)

    # One selected outgoing edge from each real vertex.  Dummy -> identity is
    # implicit.  One selected incoming edge to every other real vertex, and
    # one selected endpoint edge into the dummy.
    for u in range(N):
        exactly_one(writer, layout.outgoing(u))
    for v in range(1, N):
        exactly_one(writer, (layout.edge[u][v] for u in range(N) if u != v))
    exactly_one(writer, (layout.end[u] for u in range(1, N)))

    # kind[u] records whether u takes its cost-one rotation edge, is the path
    # endpoint, or takes a real edge of append cost 2,...,n.  The selected edge
    # implies one kind, and exactly-one prevents a spurious second kind.
    for u in range(N):
        for v in range(1, N):
            e = layout.edge[u][v]
            if not e:
                continue
            d = append_cost(perms[u], perms[v])
            writer.clause([-e, layout.kind[u][0 if d == 1 else d]])
        if layout.end[u]:
            writer.clause([-layout.end[u], layout.kind[u][1]])
    for u in range(N):
        exactly_one(writer, layout.kind[u])

    # Designate exactly one omitted rotation edge (one break) per rotation
    # class as free.  kind 0 means that the rotation edge was selected, so a
    # free vertex is forbidden from having kind 0.  These clauses themselves
    # imply at least one break per class.
    for cycle in classes:
        exactly_one(writer, (layout.free[u] for u in cycle))
    for u in range(N):
        writer.clause([-layout.free[u], -layout.kind[u][0]])

    # adjusted[u] is u's contribution after discounting its class's free
    # break.  A rotation contributes 0.  An endpoint contributes 0 if free and
    # 1 otherwise.  A cost-d transition contributes d-2 if free and d-1
    # otherwise.  Summed over all u, this is exactly
    #
    #       total overlap penalty - ((n-1)! - 1).
    #
    # Conditional implications plus exactly-one make the value exact.
    for u in range(N):
        exactly_one(writer, layout.adjusted[u])
        writer.clause([-layout.kind[u][0], layout.adjusted[u][0]])
        writer.clause([-layout.kind[u][1], -layout.free[u],
                       layout.adjusted[u][0]])
        writer.clause([-layout.kind[u][1], layout.free[u],
                       layout.adjusted[u][1]])
        for d in range(2, n + 1):
            writer.clause([-layout.kind[u][d], -layout.free[u],
                           layout.adjusted[u][d - 2]])
            writer.clause([-layout.kind[u][d], layout.free[u],
                           layout.adjusted[u][d - 1]])

    # Exact weighted at-most constraint on the small discounted slack.  At the
    # six-symbol candidate bounds this cap is only 22,...,27, rather than
    # 141,...,146.  A negative cap is the elementary rotation-class lower
    # bound and is represented by an empty clause.
    if cap < 0:
        writer.clause([])
    else:
        state = [writer.new_vars(cap + 1) for _ in range(N + 1)]
        writer.clause([state[0][0]])
        for i in range(N):
            for s in range(cap + 1):
                for p in range(n):
                    if s + p <= cap:
                        writer.clause([-state[i][s],
                                       -layout.adjusted[i][p],
                                       state[i + 1][s + p]])
                    else:
                        writer.clause([-state[i][s],
                                       -layout.adjusted[i][p]])

    # Seed with short no-goods for the obvious cost-one cycles.  Each dynamic
    # cut is stronger: for a nonempty S not containing the fixed start, some
    # selected edge must enter S from V\\S in every Hamiltonian path.
    seed = rotation_cycles(perms, exclude_start=True)
    for cycle in seed:
        cycle = canonical_cycle(list(cycle))
        validate_cycle(layout, list(cycle))
        writer.clause([-layout.edge_var(u, v)
                       for u, v in zip(cycle, cycle[1:] + cycle[:1])])

    dynamic = (load_dynamic_subsets(cuts_path)
               if cuts_path and connectivity == "cuts" else [])
    seen = set()
    for subset in dynamic:
        subset = tuple(sorted(subset))
        validate_subset(layout, list(subset))
        if subset in seen:
            continue
        seen.add(subset)
        writer.clause(incoming_cut(layout, subset))

    rank_bits = 0
    if connectivity == "rank":
        rank_bits = add_rank_connectivity(writer, layout)
    elif connectivity != "cuts":
        raise ValueError("unknown connectivity encoding %r" % connectivity)

    writer.comment("seed-cycle-cuts=%d dynamic-cycle-cuts=%d" %
                   (len(seed), len(seen)))
    writer.close()
    size = pathlib.Path(cnf_path).stat().st_size
    return {
        "n": n,
        "permutations": N,
        "bound": bound,
        "base": base,
        "unavoidable_penalty": unavoidable,
        "discounted_base": discounted_base,
        "discounted_penalty_cap": cap,
        "variables": writer.variables,
        "clauses": writer.clauses,
        "bytes": size,
        "edge_variables": layout.edge_max,
        "seed_cycle_cuts": len(seed),
        "dynamic_cycle_cuts": len(seen),
        "connectivity": connectivity,
        "rank_bits": rank_bits,
    }, layout


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        while True:
            block = stream.read(1 << 20)
            if not block:
                return h.hexdigest()
            h.update(block)


def run_solver(solver, cnf, output, proof=None, unsat_mode=False):
    options = ["--unsat"] if unsat_mode else []
    if proof:
        command = [solver] + options + ["--quiet", "--lrat", "--no-binary",
                   "--checkproof=2", str(cnf), str(proof)]
    else:
        command = [solver] + options + ["--quiet", str(cnf)]
    before = time.monotonic()
    with open(output, "w") as stream:
        result = subprocess.run(command, stdout=stream,
                                stderr=subprocess.STDOUT, check=False)
    elapsed = time.monotonic() - before
    if result.returncode not in (10, 20):
        raise RuntimeError("solver exited %d; inspect %s" %
                           (result.returncode, output))
    return result.returncode, elapsed, command


def positive_edge_variables(model_path, edge_max):
    selected = set()
    status = None
    with open(model_path) as stream:
        for line in stream:
            if line.startswith("s "):
                status = line.strip()
            elif line.startswith("v "):
                for token in line.split()[1:]:
                    lit = int(token)
                    if 0 < lit <= edge_max:
                        selected.add(lit)
    return status, selected


def decode_successors(layout, selected):
    successor = [None] * layout.N
    for u in range(layout.N):
        hits = []
        for v in range(1, layout.N):
            e = layout.edge[u][v]
            if e and e in selected:
                hits.append(v)
        if layout.end[u] and layout.end[u] in selected:
            hits.append(DUMMY)
        if len(hits) != 1:
            raise ValueError("vertex %d has %d selected successors" %
                             (u, len(hits)))
        successor[u] = hits[0]
    return successor


def path_and_subcycles(successor):
    N = len(successor)
    order = []
    seen = set()
    u = 0
    while u != DUMMY:
        if u in seen:
            raise ValueError("normalized-start component is cyclic")
        seen.add(u)
        order.append(u)
        u = successor[u]

    cycles = []
    remaining = set(range(N)) - seen
    while remaining:
        start = min(remaining)
        cycle = []
        u = start
        while u not in cycle:
            if u == DUMMY or u in seen:
                raise ValueError("malformed cycle-cover component")
            cycle.append(u)
            remaining.discard(u)
            u = successor[u]
        if u != start:
            # Functional components are cycles; indegree one implies there can
            # be no tail.  State the invariant explicitly if a bad model is fed.
            raise ValueError("component contains a tail before its cycle")
        cycles.append(canonical_cycle(cycle))
        seen.update(cycle)
    return order, cycles


def solve(args):
    work = pathlib.Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "instance.cnf"
    cuts_file = work / "cuts.json"
    model = work / "solver.out"
    log_file = work / "run.log"
    dynamic = load_dynamic_subsets(cuts_file)
    rounds = 0

    with log_file.open("a") as log:
        while True:
            rounds += 1
            stats, layout = generate_cnf(args.n, args.bound, cnf, cuts_file,
                                         connectivity=args.connectivity)
            digest = sha256(cnf)
            code, elapsed, command = run_solver(
                args.solver, cnf, model, unsat_mode=args.unsat_mode)
            record = dict(stats)
            record.update({
                "round": rounds,
                "cnf_sha256": digest,
                "solver": command,
                "solver_exit": code,
                "seconds": round(elapsed, 6),
            })
            log.write(json.dumps(record, sort_keys=True) + "\n")
            log.flush()
            print(json.dumps(record, sort_keys=True), flush=True)

            if code == 20:
                if args.proof:
                    proof = pathlib.Path(args.proof)
                    proof.parent.mkdir(parents=True, exist_ok=True)
                    proof_out = work / "proof-solver.out"
                    pcode, pelapsed, pcommand = run_solver(
                        args.solver, cnf, proof_out, proof=proof,
                        unsat_mode=args.unsat_mode)
                    if pcode != 20:
                        raise RuntimeError("proof-producing rerun was not UNSAT")
                    proof_record = {
                        "proof_command": pcommand,
                        "proof_seconds": round(pelapsed, 6),
                        "proof_bytes": proof.stat().st_size,
                        "proof_sha256": sha256(proof),
                        "internally_checked_lrat": True,
                    }
                    log.write(json.dumps(proof_record, sort_keys=True) + "\n")
                    log.flush()
                    print(json.dumps(proof_record, sort_keys=True))
                return 0

            status, selected = positive_edge_variables(model, layout.edge_max)
            if status != "s SATISFIABLE":
                raise RuntimeError("could not parse SAT status from %s" % model)
            successor = decode_successors(layout, selected)
            order, cycles = path_and_subcycles(successor)
            if not cycles:
                perms = layout.perms
                word = append_path_word(perms, order)
                ok, missing = verify_word(args.n, word)
                if len(order) != math.factorial(args.n) or not ok:
                    raise AssertionError("decoded Hamiltonian path failed audit")
                if len(word) > args.bound:
                    raise AssertionError("decoded word exceeds requested bound")
                result = {
                    "status": "SAT",
                    "n": args.n,
                    "bound": args.bound,
                    "word_length": len(word),
                    "word": word,
                    "order": order,
                    "missing": missing,
                }
                result_path = work / "result.json"
                result_path.write_text(json.dumps(result, indent=2) + "\n")
                print("verified Hamiltonian path; result in %s" % result_path)
                return 0

            if args.connectivity == "rank":
                raise AssertionError("rank encoding admitted a disconnected model")

            old = set(dynamic)
            component_sets = [set(cycle) for cycle in cycles]
            violated = []
            # Every nonempty union of disconnected components also violates a
            # valid incoming SEC.  The union order is configurable: order two
            # is controlled growth for n=6, while zero requests all 2^k-1
            # unions and is useful for the n=5 regression certificate.
            max_order = (len(component_sets) if args.union_order == 0 else
                         min(args.union_order, len(component_sets)))
            for size in range(1, max_order + 1):
                for selection in itertools.combinations(component_sets, size):
                    violated.append(set().union(*selection))
            for vertices in violated:
                subset = tuple(sorted(vertices))
                validate_subset(layout, list(subset))
                old.add(subset)
            if len(old) == len(dynamic):
                raise AssertionError("SAT model produced no new cycle cut")
            dynamic = sorted(old)
            save_dynamic_subsets(cuts_file, args.n, dynamic)
            print("separated %d components into %d union SECs "
                  "(%d total dynamic)" %
                  (len(cycles), len(violated), len(dynamic)), flush=True)


def generate(args):
    stats, _ = generate_cnf(args.n, args.bound, args.cnf, args.cuts,
                            connectivity=args.connectivity)
    stats["cnf_sha256"] = sha256(args.cnf)
    print(json.dumps(stats, indent=2, sort_keys=True))
    return 0


def audit_cuts(args):
    class Counter:
        variables = 0

        def new_var(self):
            self.variables += 1
            return self.variables

        def new_vars(self, count):
            return [self.new_var() for _ in range(count)]

    perms = permutations(args.n)
    layout = Layout(Counter(), args.n, perms)
    subsets = load_dynamic_subsets(args.cuts)
    for subset in subsets:
        validate_subset(layout, list(subset))
        clause = incoming_cut(layout, subset)
        if len(clause) != len(subset) * (layout.N - len(subset)):
            raise AssertionError("incorrect incoming-cut cardinality")
    print("validated %d incoming subtour cuts for n=%d" %
          (len(subsets), args.n))
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    p = subparsers.add_parser("generate", help="write a deterministic CNF")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--bound", type=int, required=True)
    p.add_argument("--cnf", required=True)
    p.add_argument("--cuts")
    p.add_argument("--connectivity", choices=("cuts", "rank"), default="cuts")
    p.set_defaults(function=generate)

    p = subparsers.add_parser("solve", help="solve, adding valid cycle cuts")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--bound", type=int, required=True)
    p.add_argument("--work", required=True)
    p.add_argument("--solver", default="cadical")
    p.add_argument("--unsat-mode", action="store_true",
                   help="select the solver's UNSAT-oriented configuration")
    p.add_argument("--proof", help="write text LRAT after a final UNSAT result")
    p.add_argument("--connectivity", choices=("cuts", "rank"), default="cuts")
    p.add_argument("--union-order", type=int, default=2,
                   help="maximum component-union SEC order; 0 means all")
    p.set_defaults(function=solve)

    p = subparsers.add_parser("audit-cuts", help="validate cuts.json only")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--cuts", required=True)
    p.set_defaults(function=audit_cuts)

    args = parser.parse_args(argv)
    if args.n < 2 or args.n > 9:
        parser.error("this implementation expects 2 <= n <= 9")
    if getattr(args, "union_order", 0) < 0:
        parser.error("--union-order must be nonnegative")
    return args.function(args)


if __name__ == "__main__":
    sys.exit(main())
