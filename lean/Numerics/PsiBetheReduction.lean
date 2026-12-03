import Mathlib
import Numerics.ButheTable1

/-!
# Numerics.PsiBetheReduction

Turns the certified content of Büthe 2018, Table 1 (see `Numerics.ButheTable1`) into the
statement the frozen ψ tasks of the `explicit-sieve-analytic-inputs` track ask for:

```
∀ x : ℝ, 10^10 ≤ x → x ≤ 10^19 → |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x .
```

The reduction is the missing glue of the trusted-numerics bundle proposed in the RFC
(discussion #7470, PR #7469): the bundle has to supply the row bounds, this module turns them
into the `0.94 √x` bound on the whole range.

What is assumed, and what is proved:

* assumed (the trusted numerics input): `DecadeCertified` for the three decades `10^12`,
  `10^14`, `10^16` (24 rows), and the verified prefix on `[10^10, 10^12]`;
* proved here, with no `sorry` and no axiom beyond Lean's three:
  every `t` of `[10^10, 10^19]` lies in a block of one of the three decades
  (`decade_cover`, `decade_cover_real`), the row bound of that block gives the `0.94 √x`
  bound (`abs_psi_sub_le_of_row`, `decade_bound`), and the bounds of Table 1 are all within
  `[-0.94, 0.94]` (`Numerics.ButheTable1.bounds_D12` and friends).
-/

namespace Numerics.PsiBetheReduction

open Numerics.ButheTable1

/-- The certified content of one row of Table 1: on `[x, 2x]`,
`mLo / 100 ≤ (t − ψ t) / √t ≤ mHi / 100`, with `mLo` and `mHi` in hundredths. -/
def RowBound (x mLo mHi : ℝ) : Prop :=
  ∀ t : ℝ, x ≤ t → t ≤ 2 * x →
    mLo / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
    (t - Chebyshev.psi t) / Real.sqrt t ≤ mHi / 100

/-- One certified row whose bounds satisfy `-94 ≤ mLo` and `mHi ≤ 94` gives
`|ψ t − t| ≤ 0.94 √t` on its block. -/
theorem abs_psi_sub_le_of_row {x mLo mHi : ℝ} (hrow : RowBound x mLo mHi)
    (hLo : -94 ≤ mLo) (hHi : mHi ≤ 94) {t : ℝ} (hx : x ≤ t) (ht : t ≤ 2 * x) (hpos : 0 < t) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
  have h1 := hrow t hx ht
  have habs : |(t - Chebyshev.psi t) / Real.sqrt t| ≤ 0.94 := by
    rw [abs_le]
    constructor
    · linarith [h1.1]
    · linarith [h1.2]
  have h2 : |t - Chebyshev.psi t| = |(t - Chebyshev.psi t) / Real.sqrt t| * Real.sqrt t := by
    rw [abs_div, abs_of_pos hsqrt, div_mul_cancel₀ _ (ne_of_gt hsqrt)]
  rw [abs_sub_comm, h2]
  exact mul_le_mul_of_nonneg_right habs (le_of_lt hsqrt)

/-- Within one decade the blocks `b · 2^i`, `i ≤ k`, cover `[b, b · 2^(k+1))`: every natural
number of that range lies in one of them, with room to spare at the right end. -/
theorem decade_cover {b k n : ℕ} (hb : 1 ≤ b) (hlo : b ≤ n) (hhi : n ≤ b * 2 ^ (k + 1) - 1) :
    ∃ i ≤ k, b * 2 ^ i ≤ n ∧ n ≤ 2 * (b * 2 ^ i) - 1 := by
  set i := Nat.log 2 (n / b)
  have hdiv : 0 < n / b := Nat.div_pos hlo (by omega)
  have hpow : 2 ^ i ≤ n / b := Nat.pow_log_le_self 2 (ne_of_gt hdiv)
  have hlt : n / b < 2 ^ (i + 1) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / b)
    simpa [Nat.succ_eq_add_one] using h
  have hleft : b * 2 ^ i ≤ n := by
    calc b * 2 ^ i ≤ b * (n / b) := Nat.mul_le_mul_left b hpow
      _ ≤ n := Nat.mul_div_le n b
  have hright : n ≤ 2 * (b * 2 ^ i) - 1 := by
    have hn : n < b * 2 ^ (i + 1) := by
      calc n < b * (n / b + 1) := Nat.lt_mul_div_succ n (by omega)
        _ ≤ b * 2 ^ (i + 1) := Nat.mul_le_mul_left b (by omega)
    have heq : b * 2 ^ (i + 1) = 2 * (b * 2 ^ i) := by
      rw [pow_succ]
      ring
    have hpos : 1 ≤ 2 * (b * 2 ^ i) := by
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      nlinarith
    omega
  have hk : i ≤ k := by
    have hn : n < b * 2 ^ (k + 1) := by omega
    have hdivk : n / b < 2 ^ (k + 1) := Nat.div_lt_of_lt_mul hn
    have h3 : 2 ^ i < 2 ^ (k + 1) := lt_of_le_of_lt hpow hdivk
    have h4 : i < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  exact ⟨i, hk, hleft, hright⟩

/-- The real version: every `t` of `[b, b · 2^(k+1))` lies in a block `b · 2^i` with `i ≤ k`. -/
theorem decade_cover_real {b k : ℕ} (hb : 1 ≤ b) {t : ℝ} (hlo : (b : ℝ) ≤ t)
    (hhi : t < (b : ℝ) * 2 ^ (k + 1)) :
    ∃ i ≤ k, (b : ℝ) * 2 ^ i ≤ t ∧ t ≤ 2 * ((b : ℝ) * 2 ^ i) := by
  set n := ⌊t⌋₊
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg b) hlo
  have hn_lo : b ≤ n := Nat.le_floor hlo
  have hn_hi : n ≤ b * 2 ^ (k + 1) - 1 := by
    have h1 : (n : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (n : ℝ) < (b : ℝ) * 2 ^ (k + 1) := lt_of_le_of_lt h1 hhi
    have h3 : (b : ℝ) * 2 ^ (k + 1) = ((b * 2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [h3] at h2
    have h4 : n < b * 2 ^ (k + 1) := Nat.cast_lt.mp h2
    omega
  obtain ⟨i, hik, hleft, hright⟩ := decade_cover hb hn_lo hn_hi
  refine ⟨i, hik, ?_, ?_⟩
  · have h1 : ((b * 2 ^ i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hleft
    have h2 : ((b * 2 ^ i : ℕ) : ℝ) = (b : ℝ) * 2 ^ i := by push_cast; rfl
    have h3 : (n : ℝ) ≤ t := Nat.floor_le ht0
    linarith
  · have h1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have h2 : (n : ℝ) ≤ ((2 * (b * 2 ^ i) - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hright
    have h3 : ((2 * (b * 2 ^ i) - 1 : ℕ) : ℝ) + 1 = 2 * ((b : ℝ) * 2 ^ i) := by
      have hpos : 1 ≤ 2 * (b * 2 ^ i) := by
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        nlinarith
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    linarith

/-- A certified decade: the row bounds of the `k + 1` rows `b · 2^i`, `i ≤ k`. -/
def DecadeCertified (b k : ℕ) (mLo mHi : ℕ → ℤ) : Prop :=
  ∀ i ≤ k, RowBound ((b : ℝ) * 2 ^ i) (mLo i : ℝ) (mHi i : ℝ)

/-- A certified decade whose bounds stay inside `[-0.94, 0.94]` gives `|ψ t − t| ≤ 0.94 √t`
on `[b, b · 2^(k+1))`. -/
theorem decade_bound {b k : ℕ} {mLo mHi : ℕ → ℤ} (hb : 1 ≤ b)
    (hcert : DecadeCertified b k mLo mHi)
    (hbnd : ∀ i : Fin (k + 1), -94 ≤ mLo i ∧ mHi i ≤ 94)
    {t : ℝ} (hlo : (b : ℝ) ≤ t) (hhi : t < (b : ℝ) * 2 ^ (k + 1)) (hpos : 0 < t) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  obtain ⟨i, hik, hx, ht⟩ := decade_cover_real hb hlo hhi
  obtain ⟨h1, h2⟩ := hbnd ⟨i, by omega⟩
  exact abs_psi_sub_le_of_row (hcert i hik) (by exact_mod_cast h1) (by exact_mod_cast h2)
    hx ht hpos

/-- **The reduction.**  The verified prefix on `[10^10, 10^12]` together with the certified
Table 1 rows of the three decades `10^12`, `10^14`, `10^16` gives the two-sided `0.94 √x`
bound on `[10^10, 10^19]`. -/
theorem psi_abs_094_on_1e10_1e19
    (hPrefix : ∀ t : ℝ, (10 : ℝ) ^ 10 ≤ t → t ≤ (10 : ℝ) ^ 12 →
      |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t)
    (hD12 : DecadeCertified (10 ^ 12) 6 mLoD12 mHiD12)
    (hD14 : DecadeCertified (10 ^ 14) 6 mLoD14 mHiD14)
    (hD16 : DecadeCertified (10 ^ 16) 9 mLoD16 mHiD16) :
    ∀ t : ℝ, (10 : ℝ) ^ 10 ≤ t → t ≤ (10 : ℝ) ^ 19 →
      |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  intro t hlo hhi
  by_cases h12 : t ≤ (10 : ℝ) ^ 12
  · exact hPrefix t hlo h12
  · have h12' : (10 : ℝ) ^ 12 < t := lt_of_not_ge h12
    have hpos : 0 < t := by linarith
    have hA_top : ((10 ^ 12 : ℕ) : ℝ) * 2 ^ (6 + 1) = (10 : ℝ) ^ 12 * 2 ^ 7 := by norm_num
    have hB_top : ((10 ^ 14 : ℕ) : ℝ) * 2 ^ (6 + 1) = (10 : ℝ) ^ 14 * 2 ^ 7 := by norm_num
    have hC_top : ((10 ^ 16 : ℕ) : ℝ) * 2 ^ (9 + 1) = (10 : ℝ) ^ 16 * 2 ^ 10 := by norm_num
    have h12_cast : ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num
    have h14_cast : ((10 ^ 14 : ℕ) : ℝ) = (10 : ℝ) ^ 14 := by norm_num
    have h16_cast : ((10 ^ 16 : ℕ) : ℝ) = (10 : ℝ) ^ 16 := by norm_num
    have hAB : (10 : ℝ) ^ 14 ≤ (10 : ℝ) ^ 12 * 2 ^ 7 := by norm_num
    have hBC : (10 : ℝ) ^ 16 ≤ (10 : ℝ) ^ 14 * 2 ^ 7 := by norm_num
    have hC19 : (10 : ℝ) ^ 19 < (10 : ℝ) ^ 16 * 2 ^ 10 := by norm_num
    by_cases hA : t < (10 : ℝ) ^ 12 * 2 ^ 7
    · exact decade_bound (by norm_num) hD12
        (fun i => ⟨(bounds_D12 i).1, (bounds_D12 i).2.2.2⟩)
        (by rw [h12_cast]; exact le_of_lt h12')
        (by rw [hA_top]; exact hA) hpos
    · have hA' : (10 : ℝ) ^ 12 * 2 ^ 7 ≤ t := le_of_not_gt hA
      by_cases hB : t < (10 : ℝ) ^ 14 * 2 ^ 7
      · exact decade_bound (by norm_num) hD14
          (fun i => ⟨(bounds_D14 i).1, (bounds_D14 i).2.2.2⟩)
          (by rw [h14_cast]; exact le_trans hAB hA')
          (by rw [hB_top]; exact hB) hpos
      · have hB' : (10 : ℝ) ^ 14 * 2 ^ 7 ≤ t := le_of_not_gt hB
        exact decade_bound (by norm_num) hD16
          (fun i => ⟨(bounds_D16 i).1, (bounds_D16 i).2.2.2⟩)
          (by rw [h16_cast]; exact le_trans hBC hB')
          (by rw [hC_top]; exact lt_of_le_of_lt hhi hC19) hpos

end Numerics.PsiBetheReduction
