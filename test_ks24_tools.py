#!/usr/bin/env python3
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from ks24_checker import (
    blocking_clause_for_coloring,
    find_010_coloring,
    four_coloring,
    graph_summary,
    normalize_edges,
    parse_model_file,
    triangles_from_edges,
    validate_010_coloring,
)
from ks24_cnf_schema import VarMap, all_clauses, clause_count, write_dimacs


class GeneratorTests(unittest.TestCase):
    def test_clause_counts_match_iterator_for_small_n(self) -> None:
        flag_sets = [
            (False, False, False, False),
            (True, False, False, False),
            (False, True, True, True),
            (True, True, True, True),
        ]
        for n in range(4, 9):
            for flags in flag_sets:
                with self.subTest(n=n, flags=flags):
                    vm = VarMap(n, include_four_color=flags[1], include_critical=flags[2])
                    actual = sum(1 for _ in all_clauses(n, vm, *flags))
                    self.assertEqual(actual, clause_count(n, *flags))

    def test_dimacs_header_matches_emitted_clause_count(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "tiny.cnf"
            write_dimacs(path, 5, True, True, True, True)
            lines = path.read_text(encoding="utf-8").splitlines()
        header = next(line for line in lines if line.startswith("p cnf "))
        _, _, var_count, clause_count_text = header.split()
        self.assertEqual(int(var_count), 60)
        self.assertEqual(int(clause_count_text), sum(1 for line in lines if line and not line.startswith(("c", "p"))))


class CheckerTests(unittest.TestCase):
    def test_k3_has_010_coloring(self) -> None:
        edges = normalize_edges(3, [(0, 1), (0, 2), (1, 2)])
        triangles = triangles_from_edges(3, edges)
        mask = find_010_coloring(3, edges, triangles)
        self.assertIsNotNone(mask)
        self.assertEqual(validate_010_coloring(3, edges, triangles, mask or 0), [])

    def test_k4_is_not_010_colorable(self) -> None:
        edges = normalize_edges(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
        self.assertIsNone(find_010_coloring(4, edges))

    def test_four_coloring_accepts_k4_rejects_k5(self) -> None:
        k4 = normalize_edges(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
        k5 = normalize_edges(5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
        self.assertIsNotNone(four_coloring(4, k4))
        self.assertIsNone(four_coloring(5, k5))

    def test_squarefree_detects_c4(self) -> None:
        c4 = normalize_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)])
        summary = graph_summary(4, c4, check_four_color=False, find_coloring=False)
        self.assertFalse(summary["squarefree"])
        self.assertGreaterEqual(summary["squarefree_failure_count"], 1)

    def test_blocking_clause_length(self) -> None:
        # n=4, ones={0,1}; zeros={2,3}; C(2,2)+C(2,3)=1.
        self.assertEqual(len(blocking_clause_for_coloring(4, 0b0011)), 1)
        # n=5, ones={0,1}; zeros={2,3,4}; C(2,2)+C(3,3)=2.
        self.assertEqual(len(blocking_clause_for_coloring(5, 0b00011)), 2)

    def test_parse_model_file_accepts_common_solver_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "model.out"
            path.write_text("SAT\nv 1 -2 0\n3 -4 0\n", encoding="utf-8")
            self.assertEqual(parse_model_file(path), [1, -2, 3, -4])


if __name__ == "__main__":
    unittest.main()
