#!/usr/bin/env python3
"""Unit & Lean 4 kernel integration tests for FEL 2.0 (tools/fel2.py)."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import fel2  # noqa: E402

MILESTONE1 = ROOT / "examples" / "fel2_milestone1" / "dmsi_goals.fel2"


class Fel2Milestone1Test(unittest.TestCase):
    def test_canonical_idempotent_and_deterministic_lean(self):
        src = MILESTONE1.read_text(encoding="utf-8")
        p1 = fel2.parse_fel2(src)
        c1 = fel2.canonical_fel2(p1)
        p2 = fel2.parse_fel2(c1)
        c2 = fel2.canonical_fel2(p2)
        self.assertEqual(c1, c2, "Canonical FEL 2.0 printer must be strictly idempotent")

        lean1, _, thms1 = fel2.compile_to_lean(p1)
        lean2, _, thms2 = fel2.compile_to_lean(p2)
        self.assertEqual(lean1, lean2, "Same FEL 2.0 AST must produce byte-identical Lean 4")
        self.assertEqual(thms1, thms2)
        self.assertEqual(len(thms1), 5)

    def test_live_lean_kernel_verification_milestone1(self):
        src = MILESTONE1.read_text(encoding="utf-8")
        res = fel2.verify_fel2(src)
        self.assertTrue(res["ok"], f"FEL 2.0 verification failed: {res}")
        self.assertEqual(res["bad_axioms"], [])
        self.assertEqual(res["axioms"]["FEL2Milestone1.neumann_telescope"], [])
        self.assertEqual(res["axioms"]["FEL2Milestone1.P1_nilpotent_resolvent_exact"], [])
        self.assertIn("FEL2Milestone1.P3_height3_zero_deep_intervals", res["axioms"])
        self.assertIn("FEL2Milestone1.M4_riemannian_gradient_lyapunov", res["axioms"])
        self.assertIn("FEL2Milestone1.M7_second_order_flow_sublevel_trap", res["axioms"])

    def test_negative_error_maps_to_fel_line(self):
        bad_fel = """
Namespace BadDemo.

Theorem broken (x : Nat) : x + 1 = x.
Proof:
  By arithmetic.
End.
"""
        res = fel2.verify_fel2(bad_fel)
        self.assertFalse(res["ok"])
        self.assertTrue(len(res["errors"]) >= 1)
        self.assertEqual(res["errors"][0]["fel_text"], "By arithmetic.")

    def test_empirical_premise_not_axiom(self):
        emp_fel = """
Namespace EmpDemo.

Empirical rcd_n1000_snr [sha256:deadbeef] : 5 ≤ 6.

Theorem uses_emp (h : rcd_n1000_snr) : rcd_n1000_snr.
Proof:
  By exact h.
End.
"""
        res = fel2.verify_fel2(emp_fel)
        self.assertTrue(res["ok"], f"Empirical bridge failed: {res}")
        self.assertEqual(res["axioms"]["EmpDemo.uses_emp"], [])


if __name__ == "__main__":
    unittest.main()
