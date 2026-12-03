import Mathlib

/-!
# Numerics.ButheTable1

Jan Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018) 1991–2009,
arXiv:1511.02032v2, §6, Table 1.  Each row `(x, M⁻, M⁺)` states that for every
`t ∈ [x, 2x]`

```
M⁻ ≤ (t − ψ t) / √t ≤ M⁺ .
```

The rows come in four decades, each a dyadic chain `x = b · 2^i`:

| decade | base `b` | rows `i` | blocks cover |
| --- | --- | --- | --- |
| D10 | `10^10` | `0..6` | `[10^10, 1.28·10^11]` |
| D12 | `10^12` | `0..6` | `[10^12, 1.28·10^14]` |
| D14 | `10^14` | `0..6` | `[10^14, 1.28·10^16]` |
| D16 | `10^16` | `0..9` | `[10^16, 1.024·10^19]` |

That is 7 + 7 + 7 + 10 = 31 rows.  The seven D10 rows are subsumed by the verified prefix on
`[10^10, 10^12]`, so a reduction only needs the 24 rows of D12, D14 and D16.

The bounds are stored as exact rationals in hundredths (`-80` means `-0.80`), so every finite
statement about the table is decidable in the kernel and is checked by `decide` below.

Transcription cross-check (31/31 rows agree):

* `PrimeNumberTheoremAnd/IEANTN/Buthe.lean`, `table_1`, in
  `AlexKontorovich/PrimeNumberTheoremAnd`;
* the 24 `M⁺` rows quoted in goldbach-proofs discussion #7876 and the 15 `M⁻` rows quoted in
  discussion #7565, both read from the paper.

This module carries the data and its finite checks only.  It does not prove the row bounds:
those are Büthe's computed results and are the content a trusted certificate has to supply.
-/

namespace Numerics.ButheTable1

/-- The left endpoint of row `i` of the decade with base `b`. -/
def blockLeft (b i : ℕ) : ℕ := b * 2 ^ i

/-! ### Decade D10 (base `10^10`, rows `0..6`) -/

/-- Lower bound `M⁻` in hundredths. -/
def mLoD10 : ℕ → ℤ
  | 0 => -77
  | 1 => -75
  | 2 => -73
  | 3 => -80
  | 4 => -88
  | 5 => -88
  | 6 => -66
  | _ => 0

/-- Upper bound `M⁺` in hundredths. -/
def mHiD10 : ℕ → ℤ
  | 0 => 85
  | 1 => 64
  | 2 => 80
  | 3 => 86
  | 4 => 68
  | 5 => 78
  | 6 => 74
  | _ => 0

/-! ### Decade D12 (base `10^12`, rows `0..6`) -/

/-- Lower bound `M⁻` in hundredths. -/
def mLoD12 : ℕ → ℤ
  | 0 => -80
  | 1 => -79
  | 2 => -73
  | 3 => -80
  | 4 => -80
  | 5 => -67
  | 6 => -78
  | _ => 0

/-- Upper bound `M⁺` in hundredths. -/
def mHiD12 : ℕ → ℤ
  | 0 => 81
  | 1 => 76
  | 2 => 73
  | 3 => 76
  | 4 => 68
  | 5 => 93
  | 6 => 77
  | _ => 0

/-! ### Decade D14 (base `10^14`, rows `0..6`) -/

/-- Lower bound `M⁻` in hundredths. -/
def mLoD14 : ℕ → ℤ
  | 0 => -79
  | 1 => -60
  | 2 => -65
  | 3 => -81
  | 4 => -66
  | 5 => -74
  | 6 => -73
  | _ => 0

/-- Upper bound `M⁺` in hundredths. -/
def mHiD14 : ℕ → ℤ
  | 0 => 72
  | 1 => 76
  | 2 => 73
  | 3 => 88
  | 4 => 86
  | 5 => 86
  | 6 => 66
  | _ => 0

/-! ### Decade D16 (base `10^16`, rows `0..9`) -/

/-- Lower bound `M⁻` in hundredths. -/
def mLoD16 : ℕ → ℤ
  | 0 => -88
  | 1 => -87
  | 2 => -65
  | 3 => -82
  | 4 => -71
  | 5 => -78
  | 6 => -94
  | 7 => -94
  | 8 => -82
  | 9 => -83
  | _ => 0

/-- Upper bound `M⁺` in hundredths. -/
def mHiD16 : ℕ → ℤ
  | 0 => 74
  | 1 => 70
  | 2 => 73
  | 3 => 77
  | 4 => 92
  | 5 => 71
  | 6 => 82
  | 7 => 75
  | 8 => 86
  | 9 => 94
  | _ => 0

/-! ### Finite checks, all decided in the kernel -/

/-- Every bound of the D10 decade lies in `[-0.94, 0.94]`. -/
theorem bounds_D10 : ∀ i : Fin 7, -94 ≤ mLoD10 i ∧ mLoD10 i ≤ 94 ∧ -94 ≤ mHiD10 i ∧ mHiD10 i ≤ 94 := by
  decide

/-- Every bound of the D12 decade lies in `[-0.94, 0.94]`. -/
theorem bounds_D12 : ∀ i : Fin 7, -94 ≤ mLoD12 i ∧ mLoD12 i ≤ 94 ∧ -94 ≤ mHiD12 i ∧ mHiD12 i ≤ 94 := by
  decide

/-- Every bound of the D14 decade lies in `[-0.94, 0.94]`. -/
theorem bounds_D14 : ∀ i : Fin 7, -94 ≤ mLoD14 i ∧ mLoD14 i ≤ 94 ∧ -94 ≤ mHiD14 i ∧ mHiD14 i ≤ 94 := by
  decide

/-- Every bound of the D16 decade lies in `[-0.94, 0.94]`. -/
theorem bounds_D16 : ∀ i : Fin 10, -94 ≤ mLoD16 i ∧ mLoD16 i ≤ 94 ∧ -94 ≤ mHiD16 i ∧ mHiD16 i ≤ 94 := by
  decide

end Numerics.ButheTable1
