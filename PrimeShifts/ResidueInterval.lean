module
public import PrimeShifts.PairRootsCRT
public import Mathlib.Data.Int.CardIntervalMod
@[expose] public section

/-! Discrepancy for one residue class in a finite interval. -/

namespace PrimeShifts
open Finset

/-- The count of a single residue differs from its expected count by at most one. -/
theorem residue_count_error (A B d r : ℕ) (hab : A ≤ B) (hd : 0 < d) :
    |(({n ∈ Ico A B | n ≡ r [MOD d]}.card : ℕ) : ℚ) - ((B - A : ℕ) : ℚ) / d| ≤ 1 := by
  let x : ℚ := ((A : ℚ) - r) / d
  let y : ℚ := ((B : ℚ) - r) / d
  have hxy : x ≤ y := by
    dsimp [x, y]
    gcongr
  have hceil : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy
  have hc := Nat.Ico_filter_modEq_card A B hd r
  change (({n ∈ Ico A B | n ≡ r [MOD d]}.card : ℕ) : ℤ) =
    max (⌈y⌉ - ⌈x⌉) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr hceil)] at hc
  have hcq : (({n ∈ Ico A B | n ≡ r [MOD d]}.card : ℕ) : ℚ) =
      (⌈y⌉ : ℚ) - (⌈x⌉ : ℚ) := by exact_mod_cast hc
  have hlen : (((B - A : ℕ) : ℚ) / d) = y - x := by
    dsimp [x, y]
    rw [Nat.cast_sub hab]
    ring
  rw [hcq, hlen, abs_le]
  have hx1 : x ≤ (⌈x⌉ : ℚ) := Int.le_ceil x
  have hx2 : (⌈x⌉ : ℚ) < x + 1 := Int.ceil_lt_add_one x
  have hy1 : y ≤ (⌈y⌉ : ℚ) := Int.le_ceil y
  have hy2 : (⌈y⌉ : ℚ) < y + 1 := Int.ceil_lt_add_one y
  constructor <;> linarith

end PrimeShifts
