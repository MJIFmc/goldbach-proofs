#!/usr/bin/env python3
"""The Numerics modules of the trusted explicit-numerics package (RFC: research/notes,
discussion #7470, PR #7469) are importable without being listed in gap.imports, exactly like
Mathlib and the pinned GRH modules.  A segment that does not start with a capital letter, and
the bare root, stay out.
"""

import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import goldbach as cli  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
THM = b"theorem Conjectures.Goldbach.X : True := trivial\n"


def proof(*imports: str) -> bytes:
    return b"".join(f"import {name}\n".encode() for name in imports) + b"\n" + THM


class NumericsImportTest(unittest.TestCase):
    def test_importable_without_being_listed(self):
        cli.local_check_proof(proof("Mathlib", "Numerics.Smoke"), {"imports": []}, REPO)
        cli.local_check_proof(
            proof("Mathlib", "Numerics.ButheTable1", "Numerics.PsiBetheReduction"),
            {"imports": []}, REPO)

    def test_lowercase_segment_is_refused(self):
        with self.assertRaises(SystemExit) as caught:
            cli.local_check_proof(proof("Mathlib", "Numerics.x"), {"imports": []}, REPO)
        self.assertIn("is not allowed", str(caught.exception))

    def test_bare_root_is_refused(self):
        with self.assertRaises(SystemExit) as caught:
            cli.local_check_proof(proof("Numerics"), {"imports": []}, REPO)
        self.assertIn("is not allowed", str(caught.exception))

    def test_mathlib_and_grh_are_unaffected(self):
        cli.local_check_proof(proof("Mathlib", "Main", "New.Main"), {"imports": []}, REPO)


if __name__ == "__main__":
    unittest.main()
