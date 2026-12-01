module
public import PrimeShifts.DenominatorLowerBound
public import PrimeShifts.PrimePairBridge
@[expose] public section

/-! Explicit single-shift prime pair bounds from the Selberg sieve. -/

namespace PrimeShifts

/-- Explicit even positive-shift prime-pair bound. -/
theorem prime_pair_explicit (A B k z z₀ m : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hab : A ≤ B) (hm0 : m ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤
      ((B - A : ℕ) : ℝ) * (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2 +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  have hz₀ : 1 ≤ z₀ := by
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm2 : 1 ≤ m^2 := by nlinarith
    omega
  have hlog : 0 < Real.log ((m : ℝ) + 1) := by
    apply Real.log_pos
    have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    linarith
  have hF : 0 < 2 * singularFactor k := mul_pos (by norm_num) (singularFactor_pos k)
  have hbase : 0 < (Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k) :=
    div_pos (sq_pos_of_pos hlog) hF
  have hden := denominator_log_square A B m k z z₀ hk hk0 hm0 hm hz
  have hmain := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ ((B-A : ℕ) : ℝ) by positivity) hbase hden
  have hupper := pairPrime_count_bound_exceptions A B k z z₀ hk hab hz₀
  have heq : ((B-A : ℕ) : ℝ) /
      ((Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k)) =
      ((B-A : ℕ) : ℝ) * (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2 := by
    field_simp
  rw [heq] at hmain
  linarith

/-- Explicit even negative-shift prime-pair bound. -/
theorem prime_pair_explicit_negative (A B k z z₀ m : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hab : A ≤ B) (hm0 : m ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
      ((B - k - (A - k) : ℕ) : ℝ) * (2 * singularFactor k) /
        (Real.log ((m : ℝ) + 1))^2 +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [negative_shift_card A B k]
  exact prime_pair_explicit (A-k) (B-k) k z z₀ m hk hk0 (by omega) hm0 hm hz

/-- Explicit bound for a positive shift in the paper's block notation. -/
theorem covered_prime_explicit (X Y : ℝ) (k z z₀ m : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hblock : ⌊X⌋₊ ≤ ⌊X+Y⌋₊) (hm0 : m ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
      ((⌊X+Y⌋₊ + 1 - (⌊X⌋₊ + 1) : ℕ) : ℝ) * (2 * singularFactor k) /
        (Real.log ((m : ℝ) + 1))^2 +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [covered_positive_eq]
  exact prime_pair_explicit _ _ k z z₀ m hk hk0 (by omega) hm0 hm hz

/-- Explicit bound for a negative shift in the paper's block notation. -/
theorem covered_prime_explicit_negative (X Y : ℝ) (k z z₀ m : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hblock : ⌊X⌋₊ ≤ ⌊X+Y⌋₊) (hm0 : m ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
      ((⌊X+Y⌋₊ + 1 - k - (⌊X⌋₊ + 1 - k) : ℕ) : ℝ) * (2 * singularFactor k) /
        (Real.log ((m : ℝ) + 1))^2 +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [covered_negative_eq]
  exact prime_pair_explicit_negative _ _ k z z₀ m hk hk0 (by omega) hm0 hm hz

end PrimeShifts
