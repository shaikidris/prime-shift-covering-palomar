module
public import PrimeShifts.PrimePairSieve
@[expose] public section

/-! The concrete prime-pair counts in the manuscript's shift notation. -/

namespace PrimeShifts

/-- A nonnegative integral shift becomes a positive natural displacement. -/
theorem covered_positive_eq (X Y : ℝ) (k : ℕ) :
    coveredBySingleShift X Y (k : ℤ) =
      (Finset.Ico (⌊X⌋₊ + 1) (⌊X + Y⌋₊ + 1)).filter
        (fun n => n.Prime ∧ (n+k).Prime) := by
  ext n
  simp only [coveredBySingleShift, primesInBlock, Finset.mem_filter,
    Finset.mem_Ioc, Finset.mem_Ico]
  have hcast : (0 : ℤ) ≤ (n : ℤ) + (k : ℤ) := by positivity
  simp only [← Int.natCast_add, Int.toNat_natCast]
  simp only [Int.natCast_nonneg, true_and]
  simp only [Nat.succ_le_iff, Nat.lt_succ_iff]
  tauto

/-- A nonpositive integral shift becomes a natural subtraction displacement. -/
theorem covered_negative_eq (X Y : ℝ) (k : ℕ) :
    coveredBySingleShift X Y (-(k : ℤ)) =
      (Finset.Ico (⌊X⌋₊ + 1) (⌊X + Y⌋₊ + 1)).filter
        (fun n => n.Prime ∧ (n-k).Prime) := by
  ext n
  simp only [coveredBySingleShift, primesInBlock, Finset.mem_filter,
    Finset.mem_Ioc, Finset.mem_Ico]
  by_cases hnk : k ≤ n
  · have hcast : (0 : ℤ) ≤ (n : ℤ) + -(k : ℤ) := by
      have hh : (k : ℤ) ≤ n := by exact_mod_cast hnk
      omega
    have heq : ((n : ℤ) + -(k : ℤ)).toNat = n-k := by
      rw [← sub_eq_add_neg, ← Int.natCast_sub hnk, Int.toNat_natCast]
    simp only [hcast, heq, true_and]
    simp only [Nat.succ_le_iff, Nat.lt_succ_iff]
    tauto
  · have hcast : ¬(0 : ℤ) ≤ (n : ℤ) + -(k : ℤ) := by
      have hh : (n : ℤ) < k := by exact_mod_cast (show n < k by omega)
      omega
    have hzero : n-k = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hcast, hzero, Nat.not_prime_zero]

/-- The concrete sieve bound for a nonnegative even shift. -/
theorem covered_positive_bound (X Y : ℝ) (k z z₀ : ℕ) (hk : Even k)
    (hblock : ⌊X⌋₊ ≤ ⌊X+Y⌋₊) (hz₀ : 1 ≤ z₀) :
    ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
      ((⌊X+Y⌋₊ + 1 - (⌊X⌋₊ + 1) : ℕ) : ℝ) /
        selbergDenom (pairBoundingSieve (⌊X⌋₊ + 1) (⌊X+Y⌋₊ + 1) k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [covered_positive_eq]
  exact pairPrime_count_bound_exceptions _ _ k z z₀ hk (by omega) hz₀

/-- The concrete sieve bound for a nonpositive even shift. -/
theorem covered_negative_bound (X Y : ℝ) (k z z₀ : ℕ) (hk : Even k)
    (hblock : ⌊X⌋₊ ≤ ⌊X+Y⌋₊) (hz₀ : 1 ≤ z₀) :
    ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
      ((⌊X+Y⌋₊ + 1 - k - (⌊X⌋₊ + 1 - k) : ℕ) : ℝ) /
        selbergDenom (pairBoundingSieve (⌊X⌋₊ + 1 - k) (⌊X+Y⌋₊ + 1 - k) k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [covered_negative_eq]
  exact negative_even_shift_bound_exceptions _ _ k z z₀ hk (by omega) hz₀

end PrimeShifts
