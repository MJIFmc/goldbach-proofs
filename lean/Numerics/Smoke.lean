import Mathlib

/-!
# Numerics.Smoke

A minimal module of the proposed `Numerics` trusted package (RFC: research/notes,
discussion #7470, PR #7469).  It exists only to validate the `claim -> submit` chain end to
end: a task file may import it without listing it in `gap.imports`, exactly like `Mathlib`
and the pinned GRH modules, and it counts as zero community dependencies.

The module is deliberately tiny and self-contained: it imports `Mathlib` and nothing else, so
the trusted baseline can carry its olean without any further wiring.  Every declaration is
proved; there is no `sorry` and no axiom beyond Lean's own three.
-/

namespace Numerics.Smoke

/-- The smoke test itself: a task file that imports this module elaborates. -/
theorem smoke_two_add_two : (2 : ℕ) + 2 = 4 := by
  norm_num

/-- A second, slightly less trivial declaration, so that the module is not a single
`rfl`-shaped line: `√(x²) = x` for `x ≥ 0`. -/
theorem smoke_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ 2) = x :=
  Real.sqrt_sq hx

/-- And one arithmetic bound of the shape the numerics bundle will use. -/
theorem smoke_sqrt_le_self {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 0 ≤ x := by linarith
  have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h1
  nlinarith [Real.sqrt_nonneg x]

end Numerics.Smoke
