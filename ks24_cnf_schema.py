#!/usr/bin/env python3
"""
DIMACS CNF schema generator for the original ray-counting 3D Kochen--Specker
minimum search.

Default target: n=24.

Variables:
  e(i,j)      edge/orthogonality variable, 0 <= i < j < n
  t(i,j,k)    triangle variable, 0 <= i < j < k < n
Optional:
  q(v,c)      existential proper 4-colouring witness, c in {0,1,2,3}
  d(r,v)      existential 010-colouring witness of G-r, v != r

The generator streams clauses; it does not materialize the CNF in memory.
The full all-colourings non-010 expansion for n=24 contains 16,777,216
clauses and 5,402,263,552 literal occurrences, so use --include-non010 only
when a large output file is intended. For proof-producing runs, use a SAT solver
with learned/co-certificate non-010 blocking clauses instead of the full expansion.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from itertools import combinations
from pathlib import Path
from typing import Dict, Iterable, Iterator, List, Optional, Tuple

GENERATOR_VERSION = "2026-04-28.1"


def C(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


class VarMap:
    def __init__(self, n: int, include_four_color: bool = False, include_critical: bool = False):
        if n < 4:
            raise ValueError("n must be at least 4")
        self.n = n
        self.include_four_color = include_four_color
        self.include_critical = include_critical
        self.edge_id: Dict[Tuple[int, int], int] = {}
        self.tri_id: Dict[Tuple[int, int, int], int] = {}
        self.q_id: Dict[Tuple[int, int], int] = {}
        self.d_id: Dict[Tuple[int, int], int] = {}
        next_id = 1
        for i, j in combinations(range(n), 2):
            self.edge_id[(i, j)] = next_id
            next_id += 1
        for i, j, k in combinations(range(n), 3):
            self.tri_id[(i, j, k)] = next_id
            next_id += 1
        if include_four_color:
            for v in range(n):
                for c in range(4):
                    self.q_id[(v, c)] = next_id
                    next_id += 1
        if include_critical:
            for r in range(n):
                for v in range(n):
                    if v != r:
                        self.d_id[(r, v)] = next_id
                        next_id += 1
        self.num_vars = next_id - 1

    def variable_ranges(self) -> dict:
        def span(values: Iterable[int]) -> Optional[List[int]]:
            vals = list(values)
            if not vals:
                return None
            return [min(vals), max(vals)]

        return {
            "edges": span(self.edge_id.values()),
            "triangles": span(self.tri_id.values()),
            "four_color_q": span(self.q_id.values()),
            "criticality_d": span(self.d_id.values()),
        }

    def e(self, i: int, j: int) -> int:
        if i == j:
            raise ValueError("loop edge requested")
        if i > j:
            i, j = j, i
        return self.edge_id[(i, j)]

    def t(self, i: int, j: int, k: int) -> int:
        a, b, c = sorted((i, j, k))
        if a == b or b == c:
            raise ValueError("degenerate triangle requested")
        return self.tri_id[(a, b, c)]

    def q(self, v: int, c: int) -> int:
        return self.q_id[(v, c)]

    def d(self, r: int, v: int) -> int:
        return self.d_id[(r, v)]


def triangle_iff_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    for i, j, k in combinations(range(n), 3):
        tij = vm.t(i, j, k)
        eij, eik, ejk = vm.e(i, j), vm.e(i, k), vm.e(j, k)
        # t -> each edge
        yield [-tij, eij]
        yield [-tij, eik]
        yield [-tij, ejk]
        # all three edges -> t
        yield [-eij, -eik, -ejk, tij]


def squarefree_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    # For every 4-set {a,b,c,d}, forbid the three possible 4-cycles.
    for a, b, c, d in combinations(range(n), 4):
        yield [-vm.e(a, b), -vm.e(b, c), -vm.e(c, d), -vm.e(a, d)]
        yield [-vm.e(a, b), -vm.e(b, d), -vm.e(c, d), -vm.e(a, c)]
        yield [-vm.e(a, c), -vm.e(b, c), -vm.e(b, d), -vm.e(a, d)]


def min_degree_clauses(n: int, vm: VarMap, min_degree: int = 3) -> Iterator[List[int]]:
    # At least k true among m variables: for each subset S of size m-k+1,
    # OR(S) must be true. Here m=n-1 and k=3, so size n-3.
    for v in range(n):
        nbrs = [u for u in range(n) if u != v]
        subset_size = len(nbrs) - min_degree + 1
        for S in combinations(nbrs, subset_size):
            yield [vm.e(v, u) for u in S]


def vertex_in_triangle_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    for v in range(n):
        others = [u for u in range(n) if u != v]
        yield [vm.t(v, j, k) for j, k in combinations(others, 2)]


def non010_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    # For each colouring x in {0,1}^n, block it by requiring either
    # an edge among 1-coloured vertices or a triangle among 0-coloured vertices.
    for mask in range(1 << n):
        ones = [i for i in range(n) if (mask >> i) & 1]
        zeros = [i for i in range(n) if not ((mask >> i) & 1)]
        clause: List[int] = []
        clause.extend(vm.e(i, j) for i, j in combinations(ones, 2))
        clause.extend(vm.t(i, j, k) for i, j, k in combinations(zeros, 3))
        if not clause:
            raise AssertionError("empty non-010 blocking clause; impossible for n >= 3")
        yield clause


def triangle_unique_redundant_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    # Redundant in the presence of square-free + t<->edges, but useful as binary
    # geometry propagation: an orthogonal pair has at most one common orthogonal ray.
    for i, j in combinations(range(n), 2):
        rest = [v for v in range(n) if v not in (i, j)]
        for k, ell in combinations(rest, 2):
            yield [-vm.t(i, j, k), -vm.t(i, j, ell)]


def four_color_witness_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    if not vm.include_four_color:
        return
    # Exactly one graph-colour per vertex.
    for v in range(n):
        yield [vm.q(v, c) for c in range(4)]
        for c1, c2 in combinations(range(4), 2):
            yield [-vm.q(v, c1), -vm.q(v, c2)]
    # If edge ij is present, i and j cannot have the same graph-colour.
    for i, j in combinations(range(n), 2):
        for c in range(4):
            yield [-vm.e(i, j), -vm.q(i, c), -vm.q(j, c)]


def criticality_witness_clauses(n: int, vm: VarMap) -> Iterator[List[int]]:
    if not vm.include_critical:
        return
    # For each deleted vertex r, d(r,*) witnesses a 010-colouring of G-r.
    # Edge constraints: no present edge has both endpoints coloured 1.
    for r in range(n):
        live = [v for v in range(n) if v != r]
        for i, j in combinations(live, 2):
            yield [-vm.e(i, j), -vm.d(r, i), -vm.d(r, j)]
        # Triangle constraints: no present triangle has all endpoints coloured 0.
        for i, j, k in combinations(live, 3):
            yield [-vm.t(i, j, k), vm.d(r, i), vm.d(r, j), vm.d(r, k)]


def clause_count(n: int, include_non010: bool, include_four_color: bool, include_critical: bool,
                 include_triangle_unique: bool) -> int:
    count = 0
    count += 4 * C(n, 3)                      # t iff edges
    count += 3 * C(n, 4)                      # square-free
    count += n * C(n - 1, n - 3)              # degree >= 3, naive exact CNF
    count += n                                # every vertex in a triangle
    if include_non010:
        count += 1 << n
    if include_triangle_unique:
        count += C(n, 2) * C(n - 2, 2)
    if include_four_color:
        count += n                            # at least one colour
        count += n * C(4, 2)                  # at most one colour
        count += 4 * C(n, 2)                  # edge properness implications
    if include_critical:
        count += n * (C(n - 1, 2) + C(n - 1, 3))
    return count


def stats(n: int, include_non010: bool, include_four_color: bool, include_critical: bool,
          include_triangle_unique: bool) -> dict:
    vm = VarMap(n, include_four_color=include_four_color, include_critical=include_critical)
    non010_literal_occurrences = sum(C(n, r) * (C(r, 2) + C(n - r, 3)) for r in range(n + 1))
    non010_average = non010_literal_occurrences / (1 << n)
    return {
        "generator": {
            "name": "ks24_cnf_schema.py",
            "version": GENERATOR_VERSION,
        },
        "n": n,
        "include_non010": include_non010,
        "include_four_color": include_four_color,
        "include_critical": include_critical,
        "include_triangle_unique": include_triangle_unique,
        "edge_variables": C(n, 2),
        "triangle_variables": C(n, 3),
        "four_color_variables": 4 * n if include_four_color else 0,
        "criticality_variables": n * (n - 1) if include_critical else 0,
        "total_variables": vm.num_vars,
        "variable_ranges": vm.variable_ranges(),
        "clauses_triangle_iff": 4 * C(n, 3),
        "clauses_squarefree": 3 * C(n, 4),
        "clauses_min_degree_ge_3_naive": n * C(n - 1, n - 3),
        "clauses_vertex_in_triangle": n,
        "clauses_non010_all_colourings": (1 << n) if include_non010 else 0,
        "non010_literal_occurrences_in_output": non010_literal_occurrences if include_non010 else 0,
        "non010_literal_occurrences_if_included": non010_literal_occurrences,
        "non010_average_clause_length_if_included": non010_average,
        "clauses_triangle_unique_redundant": C(n, 2) * C(n - 2, 2) if include_triangle_unique else 0,
        "clauses_four_color_witness": (n + n * C(4, 2) + 4 * C(n, 2)) if include_four_color else 0,
        "clauses_criticality_witness": n * (C(n - 1, 2) + C(n - 1, 3)) if include_critical else 0,
        "total_clauses": clause_count(n, include_non010, include_four_color, include_critical, include_triangle_unique),
    }


def all_clauses(n: int, vm: VarMap, include_non010: bool, include_four_color: bool,
                include_critical: bool, include_triangle_unique: bool) -> Iterator[List[int]]:
    yield from triangle_iff_clauses(n, vm)
    yield from squarefree_clauses(n, vm)
    yield from min_degree_clauses(n, vm)
    yield from vertex_in_triangle_clauses(n, vm)
    if include_triangle_unique:
        yield from triangle_unique_redundant_clauses(n, vm)
    if include_four_color:
        yield from four_color_witness_clauses(n, vm)
    if include_critical:
        yield from criticality_witness_clauses(n, vm)
    if include_non010:
        yield from non010_clauses(n, vm)


def write_dimacs(path: Path, n: int, include_non010: bool, include_four_color: bool,
                 include_critical: bool, include_triangle_unique: bool) -> None:
    vm = VarMap(n, include_four_color=include_four_color, include_critical=include_critical)
    total = clause_count(n, include_non010, include_four_color, include_critical, include_triangle_unique)
    with path.open("w", encoding="utf-8") as f:
        f.write(f"c original ray-counting 3D KS CNF schema, n={n}\n")
        f.write("c vertex labels are 0-based in generator comments and variable maps\n")
        f.write(f"c include_non010={include_non010} include_four_color={include_four_color} ")
        f.write(f"include_critical={include_critical} include_triangle_unique={include_triangle_unique}\n")
        f.write(f"p cnf {vm.num_vars} {total}\n")
        for clause in all_clauses(n, vm, include_non010, include_four_color, include_critical, include_triangle_unique):
            f.write(" ".join(map(str, clause)))
            f.write(" 0\n")


def main() -> None:
    p = argparse.ArgumentParser(description="Generate CNF schema for small 3D KS graph search.")
    p.add_argument("--n", type=int, default=24)
    p.add_argument("--out", type=Path, help="write DIMACS CNF to this path")
    p.add_argument("--include-non010", action="store_true", help="expand all 2^n non-010 blocking clauses")
    p.add_argument("--force-full-non010", action="store_true",
                   help="permit writing the full all-colourings non-010 expansion for n >= 20")
    p.add_argument("--include-four-color", action="store_true", help="add existential 4-colourability witness constraints")
    p.add_argument("--include-critical", action="store_true", help="add vertex-critical first-counterexample witness constraints")
    p.add_argument("--include-triangle-unique", action="store_true", help="add redundant binary unique-completion clauses")
    p.add_argument("--stats-json", type=Path, help="write JSON stats/manifest to this path")
    args = p.parse_args()

    s = stats(args.n, args.include_non010, args.include_four_color, args.include_critical, args.include_triangle_unique)
    s["command"] = " ".join(sys.argv)
    print(json.dumps(s, indent=2, sort_keys=True))
    if args.stats_json:
        args.stats_json.write_text(json.dumps(s, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.out:
        if args.include_non010 and args.n >= 20 and not args.force_full_non010:
            raise SystemExit(
                "Refusing to write the full all-colourings non-010 expansion for n >= 20 "
                "without --force-full-non010. For n=24 this is 16,777,216 clauses "
                "and 5,402,263,552 literal occurrences."
            )
        write_dimacs(args.out, args.n, args.include_non010, args.include_four_color,
                     args.include_critical, args.include_triangle_unique)


if __name__ == "__main__":
    main()
