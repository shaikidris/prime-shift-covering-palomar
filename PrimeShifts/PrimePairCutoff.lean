module
public import PrimeShifts.ExplicitPrimePair
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Data.Nat.Sqrt
@[expose] public section

/-! Cutoff selection for the single-shift prime-pair bound. -/

namespace PrimeShifts

/-- A 32nd-root cutoff in the block length. -/
noncomputable def sieveCutoffRoot (L : ℕ) : ℕ := Nat.nthRoot 32 L

/-- Elementary upper and lower root-cutoff bounds. -/
theorem cutoff_facts (L : ℕ) (hL : 1 ≤ L) :
    1 ≤ sieveCutoffRoot L ∧ (sieveCutoffRoot L)^32 ≤ L ∧
      L < (sieveCutoffRoot L + 1)^32 := by
  unfold sieveCutoffRoot
  exact ⟨(Nat.le_nthRoot_iff (by decide : 32 ≠ 0)).2 (by simpa using hL),
    Nat.pow_nthRoot_le (Or.inl (by decide : 32 ≠ 0)),
    Nat.lt_pow_nthRoot_add_one (by decide : 32 ≠ 0) L⟩

/-- The explicit sieve error is at most eighteen times the square root of the block length. -/
theorem cutoff_power_error (L : ℕ) (hL : 1 ≤ L) :
    ((((sieveCutoffRoot L)^2)^2 + 1)^4 + ((sieveCutoffRoot L)^2 + 1)) ≤
      18 * Nat.sqrt L := by
  let m := sieveCutoffRoot L
  have hm : 1 ≤ m := (cutoff_facts L hL).1
  have hm32 : m^32 ≤ L := (cutoff_facts L hL).2.1
  have hm16 : m^16 ≤ Nat.sqrt L := by
    apply Nat.le_sqrt'.2
    calc
      (m^16)^2 = m^32 := by ring
      _ ≤ L := hm32
  have hm4 : 1 ≤ m^4 := one_le_pow₀ hm
  have hm16one : 1 ≤ m^16 := one_le_pow₀ hm
  have hm2le : m^2 ≤ m^16 := by
    apply Nat.pow_le_pow_right hm
    omega
  have h1 : (m^2)^2 + 1 ≤ 2 * m^4 := by
    have heq : (m^2)^2 = m^4 := by ring
    omega
  have hpow : ((m^2)^2 + 1)^4 ≤ 16 * m^16 := by
    have hh := Nat.pow_le_pow_left h1 4
    nlinarith [hh]
  have hlast : m^2 + 1 ≤ 2 * m^16 := by omega
  change ((m^2)^2 + 1)^4 + (m^2 + 1) ≤ 18 * Nat.sqrt L
  nlinarith

/-- The cutoff retains a fixed fraction of the logarithm. -/
theorem cutoff_log_bound (L : ℕ) (hL : 1 ≤ L) :
    Real.log (L : ℝ) ≤ 32 * Real.log ((sieveCutoffRoot L : ℝ) + 1) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hp := (cutoff_facts L hL).2.2
  have hpR : (L : ℝ) ≤ (((sieveCutoffRoot L : ℝ) + 1)^32) := by exact_mod_cast hp.le
  have h := Real.log_le_log hLpos hpR
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- The main term after replacing the cutoff logarithm by the block logarithm. -/
theorem cutoff_main_bound (L k : ℕ) (hL : 2 ≤ L) :
    (L : ℝ) * (2 * singularFactor k) / (Real.log ((sieveCutoffRoot L : ℝ) + 1))^2 ≤
      2048 * singularFactor k * L / (Real.log (L : ℝ))^2 := by
  have hlpos : 0 < Real.log (L : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < L)
  have hmpos : 0 < Real.log ((sieveCutoffRoot L : ℝ) + 1) := by
    apply Real.log_pos
    have hh : (1 : ℝ) ≤ sieveCutoffRoot L := by exact_mod_cast (cutoff_facts L (by omega)).1
    linarith
  have hlog := cutoff_log_bound L (by omega)
  have hsquare : (Real.log (L : ℝ))^2 ≤
      1024 * (Real.log ((sieveCutoffRoot L : ℝ) + 1))^2 := by nlinarith
  have hrec : (1 : ℝ) / (Real.log ((sieveCutoffRoot L : ℝ) + 1))^2 ≤
      1024 / (Real.log (L : ℝ))^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hmpos) (sq_pos_of_pos hlpos)).2
    nlinarith
  have hF := (singularFactor_pos k).le
  have hcoef : (0 : ℝ) ≤ (L : ℝ) * (2 * singularFactor k) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrec hcoef
  convert hmul using 1 <;> ring

/-- Uniform positive even-shift prime-pair bound with the selected cutoff. -/
theorem prime_pair_cutoff_bound (A B k : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hL : 2 ≤ B-A) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤
      2048 * singularFactor k * (B-A : ℕ) / (Real.log ((B-A : ℕ) : ℝ))^2 +
      18 * (Nat.sqrt (B-A) : ℝ) := by
  let L := B-A
  let m := sieveCutoffRoot L
  have hL1 : 1 ≤ L := by omega
  have hm0 : m ≠ 0 := by have h := (cutoff_facts L hL1).1; omega
  have hab : A ≤ B := by omega
  have hpair := prime_pair_explicit A B k (m^2) (m^2) m hk hk0 hab hm0 le_rfl le_rfl
  have hmain := cutoff_main_bound L k (by omega)
  have herr : (((((m^2)^2 + 1)^4 + (m^2 + 1) : ℕ) : ℝ)) ≤
      18 * (Nat.sqrt L : ℝ) := by exact_mod_cast cutoff_power_error L hL1
  simp only [Nat.cast_add] at herr
  change (({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤ _
  change (({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤
      (L : ℝ) * (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2 +
        (((m^2)^2 + 1 : ℕ) : ℝ) ^ 4 + ((m^2 + 1 : ℕ) : ℝ) at hpair
  change ((L : ℝ) * (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2) ≤ _ at hmain
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at herr hpair
  change (({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤
    2048 * singularFactor k * L / (Real.log (L : ℝ))^2 + 18 * (Nat.sqrt L : ℝ)
  linarith

/-- Uniform negative even-shift prime-pair bound with the selected cutoff. -/
theorem prime_pair_negative_cutoff_bound (A B k : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hL : 2 ≤ B-A) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
      2048 * singularFactor k * (B-A : ℕ) / (Real.log ((B-A : ℕ) : ℝ))^2 +
      18 * (Nat.sqrt (B-A) : ℝ) := by
  let L := B-A
  let m := sieveCutoffRoot L
  have hL1 : 1 ≤ L := by omega
  have hm0 : m ≠ 0 := by have h := (cutoff_facts L hL1).1; omega
  have hab : A ≤ B := by omega
  have hpair := prime_pair_explicit_negative A B k (m^2) (m^2) m hk hk0 hab hm0 le_rfl le_rfl
  have hmain := cutoff_main_bound L k (by omega)
  have herr : (((((m^2)^2 + 1)^4 + (m^2 + 1) : ℕ) : ℝ)) ≤
      18 * (Nat.sqrt L : ℝ) := by exact_mod_cast cutoff_power_error L hL1
  have hlen : ((B-k-(A-k) : ℕ) : ℝ) ≤ L := by
    exact_mod_cast (show B-k-(A-k) ≤ B-A by omega)
  have hfac : (0 : ℝ) ≤ (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2 := by
    have hf := (singularFactor_pos k).le
    positivity
  have hlenmul := mul_le_mul_of_nonneg_right hlen hfac
  change (L : ℝ) * (2 * singularFactor k) / (Real.log ((m : ℝ) + 1))^2 ≤
    2048 * singularFactor k * L / (Real.log (L : ℝ))^2 at hmain
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at herr hpair
  change (({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
    2048 * singularFactor k * L / (Real.log (L : ℝ))^2 + 18 * (Nat.sqrt L : ℝ)
  simp only [div_eq_mul_inv] at hpair hmain hlenmul ⊢
  nlinarith

/-- Positive-shift bound in the manuscript block notation. -/
theorem covered_even_positive_cutoff (X Y : ℝ) (k : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hL : 2 ≤ (⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1)) :
    ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
      2048 * singularFactor k * ((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1) : ℕ) /
        (Real.log (((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1) : ℕ) : ℝ))^2 +
      18 * (Nat.sqrt ((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1)) : ℝ) := by
  rw [covered_positive_eq]
  exact prime_pair_cutoff_bound _ _ k hk hk0 hL

/-- Negative-shift bound in the manuscript block notation. -/
theorem covered_even_negative_cutoff (X Y : ℝ) (k : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hL : 2 ≤ (⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1)) :
    ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
      2048 * singularFactor k * ((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1) : ℕ) /
        (Real.log (((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1) : ℕ) : ℝ))^2 +
      18 * (Nat.sqrt ((⌊X+Y⌋₊ + 1) - (⌊X⌋₊ + 1)) : ℝ) := by
  rw [covered_negative_eq]
  exact prime_pair_negative_cutoff_bound _ _ k hk hk0 hL

end PrimeShifts
