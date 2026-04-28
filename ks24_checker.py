#!/usr/bin/env python3
"""
Dependency-free checkers for the n=24 Kochen--Specker graph-CNF workflow.

This module does not search the n=24 space. It validates candidate graphs, checks
the 010-colouring formula of a graph, and emits the lazy graph-level blocking
clause for a discovered 010-colouring.
"""
from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path
from typing import Dict, Iterable, Iterator, List, Optional, Sequence, Set, Tuple

from ks24_cnf_schema import VarMap

Edge = Tuple[int, int]
Triangle = Tuple[int, int, int]


def normalize_edge(n: int, edge: Sequence[int]) -> Edge:
    if len(edge) != 2:
        raise ValueError(f"edge must have two endpoints: {edge!r}")
    i, j = int(edge[0]), int(edge[1])
    if i == j:
        raise ValueError(f"loop edge is not allowed: {edge!r}")
    if not (0 <= i < n and 0 <= j < n):
        raise ValueError(f"edge endpoint outside 0..{n - 1}: {edge!r}")
    if i > j:
        i, j = j, i
    return i, j


def normalize_edges(n: int, raw_edges: Iterable[Sequence[int]]) -> Set[Edge]:
    edges: Set[Edge] = set()
    for raw in raw_edges:
        edge = normalize_edge(n, raw)
        if edge in edges:
            raise ValueError(f"duplicate edge: {edge!r}")
        edges.add(edge)
    return edges


def adjacency(n: int, edges: Set[Edge]) -> List[Set[int]]:
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def triangles_from_edges(n: int, edges: Set[Edge]) -> Set[Triangle]:
    triangles: Set[Triangle] = set()
    for i, j, k in combinations(range(n), 3):
        if (i, j) in edges and (i, k) in edges and (j, k) in edges:
            triangles.add((i, j, k))
    return triangles


def degree_failures(n: int, edges: Set[Edge], minimum: int = 3) -> List[Tuple[int, int]]:
    adj = adjacency(n, edges)
    return [(v, len(adj[v])) for v in range(n) if len(adj[v]) < minimum]


def vertices_not_in_triangles(n: int, triangles: Set[Triangle]) -> List[int]:
    covered = set()
    for tri in triangles:
        covered.update(tri)
    return [v for v in range(n) if v not in covered]


def squarefree_failures(n: int, edges: Set[Edge]) -> List[Tuple[int, int, int, int]]:
    adj = adjacency(n, edges)
    failures: List[Tuple[int, int, int, int]] = []
    for i, j in combinations(range(n), 2):
        common = sorted(adj[i].intersection(adj[j]))
        for a, b in combinations(common, 2):
            failures.append((i, a, j, b))
    return failures


def triangle_unique_failures(n: int, triangles: Set[Triangle]) -> List[Tuple[Edge, int, int]]:
    completions: Dict[Edge, List[int]] = {}
    for i, j, k in triangles:
        for a, b, c in ((i, j, k), (i, k, j), (j, k, i)):
            completions.setdefault((min(a, b), max(a, b)), []).append(c)
    failures: List[Tuple[Edge, int, int]] = []
    for edge, comps in completions.items():
        uniq = sorted(set(comps))
        for c1, c2 in combinations(uniq, 2):
            failures.append((edge, c1, c2))
    return failures


def four_coloring(n: int, edges: Set[Edge]) -> Optional[List[int]]:
    adj = adjacency(n, edges)
    colors = [-1] * n
    degrees = [len(adj[v]) for v in range(n)]

    def choose_vertex() -> int:
        best = -1
        best_key = (-1, -1)
        for v in range(n):
            if colors[v] != -1:
                continue
            saturation = len({colors[u] for u in adj[v] if colors[u] != -1})
            key = (saturation, degrees[v])
            if key > best_key:
                best = v
                best_key = key
        return best

    def dfs(colored_count: int) -> bool:
        if colored_count == n:
            return True
        v = choose_vertex()
        used = {colors[u] for u in adj[v] if colors[u] != -1}
        for c in range(4):
            if c in used:
                continue
            colors[v] = c
            if dfs(colored_count + 1):
                return True
            colors[v] = -1
        return False

    if dfs(0):
        return colors[:]
    return None


def propagate_010(
    n: int,
    edges: Set[Edge],
    triangles: Set[Triangle],
    assignment: List[int],
) -> bool:
    """Propagate edge and triangle unit consequences.

    assignment values are -1 for unknown, 0, or 1. Returns False on conflict.
    """
    changed = True
    while changed:
        changed = False
        for i, j in edges:
            ai, aj = assignment[i], assignment[j]
            if ai == 1 and aj == 1:
                return False
            if ai == 1 and aj == -1:
                assignment[j] = 0
                changed = True
            elif aj == 1 and ai == -1:
                assignment[i] = 0
                changed = True
        for i, j, k in triangles:
            vals = [assignment[i], assignment[j], assignment[k]]
            zeros = vals.count(0)
            unknowns = vals.count(-1)
            if zeros == 3:
                return False
            if zeros == 2 and unknowns == 1:
                if assignment[i] == -1:
                    assignment[i] = 1
                elif assignment[j] == -1:
                    assignment[j] = 1
                else:
                    assignment[k] = 1
                changed = True
    return True


def find_010_coloring(n: int, edges: Set[Edge], triangles: Optional[Set[Triangle]] = None) -> Optional[int]:
    """Return a colouring bitmask if the graph is 010-colourable, else None."""
    if triangles is None:
        triangles = triangles_from_edges(n, edges)
    incidence = [0] * n
    for i, j in edges:
        incidence[i] += 1
        incidence[j] += 1
    for i, j, k in triangles:
        incidence[i] += 1
        incidence[j] += 1
        incidence[k] += 1

    def choose_var(assignment: List[int]) -> int:
        best = -1
        best_score = -1
        for v, val in enumerate(assignment):
            if val == -1 and incidence[v] > best_score:
                best = v
                best_score = incidence[v]
        return best

    def dfs(assignment: List[int]) -> Optional[List[int]]:
        if not propagate_010(n, edges, triangles, assignment):
            return None
        v = choose_var(assignment)
        if v == -1:
            return assignment
        for value in (0, 1):
            nxt = assignment[:]
            nxt[v] = value
            result = dfs(nxt)
            if result is not None:
                return result
        return None

    result = dfs([-1] * n)
    if result is None:
        return None
    mask = 0
    for v, value in enumerate(result):
        if value == 1:
            mask |= 1 << v
    return mask


def coloring_list(n: int, mask: int) -> List[int]:
    return [1 if (mask >> v) & 1 else 0 for v in range(n)]


def validate_010_coloring(n: int, edges: Set[Edge], triangles: Set[Triangle], mask: int) -> List[str]:
    errors: List[str] = []
    for i, j in edges:
        if ((mask >> i) & 1) and ((mask >> j) & 1):
            errors.append(f"edge ({i},{j}) has both endpoints coloured 1")
    for i, j, k in triangles:
        if not ((mask >> i) & 1) and not ((mask >> j) & 1) and not ((mask >> k) & 1):
            errors.append(f"triangle ({i},{j},{k}) has all endpoints coloured 0")
    return errors


def blocking_clause_for_coloring(n: int, mask: int) -> List[int]:
    vm = VarMap(n)
    ones = [i for i in range(n) if (mask >> i) & 1]
    zeros = [i for i in range(n) if not ((mask >> i) & 1)]
    clause: List[int] = []
    clause.extend(vm.e(i, j) for i, j in combinations(ones, 2))
    clause.extend(vm.t(i, j, k) for i, j, k in combinations(zeros, 3))
    if not clause:
        raise ValueError("empty blocking clause")
    return clause


def parse_model_file(path: Path) -> List[int]:
    lits: List[int] = []
    for raw_line in path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith(("c", "s")):
            continue
        if line in {"SAT", "UNSAT", "UNKNOWN", "SATISFIABLE", "UNSATISFIABLE"}:
            continue
        if line.startswith("v"):
            line = line[1:].strip()
        for tok in line.split():
            try:
                lit = int(tok)
            except ValueError:
                continue
            if lit != 0:
                lits.append(lit)
    return lits


def graph_from_model(n: int, model_lits: Iterable[int]) -> Set[Edge]:
    vm = VarMap(n)
    positive = {lit for lit in model_lits if lit > 0}
    return {edge for edge, var in vm.edge_id.items() if var in positive}


def model_triangle_consistency_errors(n: int, model_lits: Iterable[int]) -> List[str]:
    vm = VarMap(n)
    positive = {lit for lit in model_lits if lit > 0}
    errors: List[str] = []
    for tri, tvar in vm.tri_id.items():
        expected = all(vm.e(i, j) in positive for i, j in combinations(tri, 2))
        actual = tvar in positive
        if expected != actual:
            errors.append(f"t{tri} is {actual}, expected {expected} from edge variables")
    return errors


def read_graph_json(path: Path, fallback_n: int) -> Tuple[int, Set[Edge]]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict):
        n = int(data.get("n", fallback_n))
        raw_edges = data["edges"]
    else:
        n = fallback_n
        raw_edges = data
    return n, normalize_edges(n, raw_edges)


def graph_summary(n: int, edges: Set[Edge], check_four_color: bool, find_coloring: bool) -> dict:
    triangles = triangles_from_edges(n, edges)
    degree_bad = degree_failures(n, edges)
    no_triangle = vertices_not_in_triangles(n, triangles)
    square_bad = squarefree_failures(n, edges)
    unique_bad = triangle_unique_failures(n, triangles)
    summary = {
        "n": n,
        "edges": len(edges),
        "triangles": len(triangles),
        "min_degree_ge_3": not degree_bad,
        "degree_failures": degree_bad,
        "every_vertex_in_triangle": not no_triangle,
        "vertices_not_in_triangles": no_triangle,
        "squarefree": not square_bad,
        "squarefree_failure_count": len(square_bad),
        "triangle_unique": not unique_bad,
        "triangle_unique_failure_count": len(unique_bad),
    }
    if check_four_color:
        coloring = four_coloring(n, edges)
        summary["four_colorable"] = coloring is not None
        summary["four_coloring"] = coloring
    if find_coloring:
        mask = find_010_coloring(n, edges, triangles)
        summary["010_colorable"] = mask is not None
        if mask is not None:
            summary["010_coloring_mask"] = mask
            summary["010_coloring"] = coloring_list(n, mask)
            summary["blocking_clause"] = blocking_clause_for_coloring(n, mask)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Validate KS graph candidates and find 010 colourings.")
    parser.add_argument("--n", type=int, default=24)
    parser.add_argument("--graph-json", type=Path, help="JSON graph: {'n': ..., 'edges': [[i,j], ...]}")
    parser.add_argument("--model", type=Path, help="SAT solver model file; positive edge variables define the graph")
    parser.add_argument("--check-model-triangles", action="store_true", help="check t variables match edge conjunctions")
    parser.add_argument("--check-four-color", action="store_true")
    parser.add_argument("--find-010", action="store_true")
    args = parser.parse_args()

    if bool(args.graph_json) == bool(args.model):
        raise SystemExit("Pass exactly one of --graph-json or --model")

    model_errors: List[str] = []
    if args.graph_json:
        n, edges = read_graph_json(args.graph_json, args.n)
    else:
        model = parse_model_file(args.model)
        n = args.n
        edges = graph_from_model(n, model)
        if args.check_model_triangles:
            model_errors = model_triangle_consistency_errors(n, model)

    summary = graph_summary(n, edges, args.check_four_color, args.find_010)
    if model_errors:
        summary["model_triangle_consistency"] = False
        summary["model_triangle_errors"] = model_errors[:20]
        summary["model_triangle_error_count"] = len(model_errors)
    elif args.check_model_triangles:
        summary["model_triangle_consistency"] = True
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
