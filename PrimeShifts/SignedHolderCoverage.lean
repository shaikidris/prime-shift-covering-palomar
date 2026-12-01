module
public import PrimeShifts.SingularMomentSmallPrimes
public import Mathlib.Analysis.MeanInequalities
public import PrimeShifts.Coverage
@[expose] public section

/-! Signed-shift Hölder bounds and the coverage lower-bound bridge. -/

namespace PrimeShifts
open Finset

/-- An absolute displacement occurs at most twice in a signed shift set. -/
theorem signed_moment_bound (H : Finset ℤ) (R t : ℕ)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) :
    (∑ h ∈ H, singularFactor h.natAbs ^ t) ≤
      2 * ∑ n ∈ Icc 1 R, singularFactor n ^ t := by
  have hmaps : ∀ h ∈ H, h.natAbs ∈ Icc 1 R := by
    intro h hh
    have hh' := hH h hh
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh'.1), hh'.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hsubset : H.filter (fun h => h.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := by
    intro h hh
    have heq := (mem_filter.mp hh).2
    have hcases := Int.natAbs_eq h
    rw [heq] at hcases
    simp only [mem_insert, mem_singleton]
    exact hcases
  have hcard : (H.filter (fun h => h.natAbs = n)).card ≤ 2 :=
    (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)
  have hfib : (∑ h ∈ H.filter (fun h => h.natAbs = n), singularFactor h.natAbs ^ t) =
      ((H.filter (fun h => h.natAbs = n)).card : ℝ) * singularFactor n ^ t := by
    calc
      _ = ∑ _h ∈ H.filter (fun h => h.natAbs = n), singularFactor n ^ t := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [(mem_filter.mp hh).2]
      _ = _ := by simp
  rw [hfib]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (singularFactor_pos n).le t)
  exact_mod_cast hcard

/-- Hölder controls a signed singular-factor sum by its integer moment. -/
theorem finite_holder (H : Finset ℤ) (t : ℕ) (ht : 1 ≤ t) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) *
        (∑ h ∈ H, singularFactor h.natAbs ^ t) ^ ((t : ℝ)⁻¹) := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h := Real.inner_le_weight_mul_Lp_of_nonneg H htR (fun _ => 1)
    (fun h => singularFactor h.natAbs) (fun _ => by norm_num)
    (fun h => (singularFactor_pos h.natAbs).le)
  simpa only [one_mul, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat, Real.rpow_natCast] using h

/-- Apply the conditional moment estimate to a signed shift set. -/
theorem signed_holder_from_mertens (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (R t : ℕ) (ht : 2 ≤ t)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) *
        (2 * (R : ℝ) * ((Real.exp (C+6) * Real.log (t+1))^t * Real.exp 8)) ^ ((t : ℝ)⁻¹) := by
  have hm := singular_moment_log_of_reciprocal C hM R t ht
  have hs := signed_moment_bound H R t hH
  have hmoment : (∑ h ∈ H, singularFactor h.natAbs ^ t) ≤
      2 * (R : ℝ) * ((Real.exp (C+6) * Real.log (t+1))^t * Real.exp 8) := by
    nlinarith
  have hnon : 0 ≤ ∑ h ∈ H, singularFactor h.natAbs ^ t := by
    apply Finset.sum_nonneg
    intro h hh
    exact pow_nonneg (singularFactor_pos h.natAbs).le _
  have hexp : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have hroot := Real.rpow_le_rpow hnon hmoment hexp
  have hK : 0 ≤ (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
  exact (finite_holder H t (by omega)).trans (mul_le_mul_of_nonneg_left hroot hK)

/-- Simplify the conditional Hölder estimate to separate its logarithmic factor. -/
theorem signed_holder_simplified (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (R t : ℕ) (ht : 2 ≤ t)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) * (2 * (R : ℝ)) ^ ((t : ℝ)⁻¹) *
        (Real.exp (C+14) * Real.log (t+1)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hlog : 0 ≤ Real.log (t+1) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ t := by positivity
    linarith
  have hB : 0 ≤ Real.exp (C+6) * Real.log (t+1) := mul_nonneg (Real.exp_pos _).le hlog
  have hD : 1 ≤ Real.exp 8 := by simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 8 by norm_num)
  have hinv : (t : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ ht0).2 ht1
  have hDpow : Real.exp 8 ^ ((t : ℝ)⁻¹) ≤ Real.exp 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD hinv
  have hrpow : ((Real.exp (C+6) * Real.log (t+1))^t : ℝ) ^ ((t : ℝ)⁻¹) =
      Real.exp (C+6) * Real.log (t+1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    simp [ht0.ne']
  have hbound := signed_holder_from_mertens C hM H R t ht hH
  have hN : 0 ≤ 2 * (R : ℝ) := by positivity
  have hpow : 0 ≤ (Real.exp (C+6) * Real.log (t+1))^t := pow_nonneg hB _
  have hrw : (2 * (R : ℝ) * ((Real.exp (C+6) * Real.log (t+1))^t * Real.exp 8)) ^ ((t : ℝ)⁻¹) =
      (2 * (R : ℝ)) ^ ((t : ℝ)⁻¹) *
        ((Real.exp (C+6) * Real.log (t+1)) * (Real.exp 8) ^ ((t : ℝ)⁻¹)) := by
    rw [Real.mul_rpow hN (mul_nonneg hpow (Real.exp_pos _).le),
      Real.mul_rpow hpow (Real.exp_pos _).le, hrpow]
  rw [hrw] at hbound
  have hq : 0 ≤ (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) * (2 * (R : ℝ)) ^ ((t : ℝ)⁻¹) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDpow hB) hq
  have heq : Real.exp (C+14) = Real.exp (C+6) * Real.exp 8 := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  nlinarith

/-- Express the conditional Hölder bound using the ratio of radius to list size. -/
theorem signed_holder_ratio (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (R t : ℕ) (ht : 2 ≤ t) (hHnonempty : H.Nonempty)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) * ((2 * (R : ℝ)) / H.card) ^ ((t : ℝ)⁻¹) *
        (Real.exp (C+14) * Real.log (t+1)) := by
  have hK : (0 : ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr hHnonempty
  have hR : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
  have h := signed_holder_simplified C hM H R t ht hH
  have heq : (H.card : ℝ) ^ (1 - (t : ℝ)⁻¹) * (2 * (R : ℝ)) ^ ((t : ℝ)⁻¹) =
      (H.card : ℝ) * ((2 * (R : ℝ)) / H.card) ^ ((t : ℝ)⁻¹) := by
    rw [Real.rpow_sub hK, Real.rpow_one, Real.div_rpow hR hK.le]
    ring
  rw [heq] at h
  exact h

/-- Real radius admissibility bounds each natural absolute displacement. -/
theorem admissible_natAbs_bound (D : ℝ) (hD : 0 ≤ D) (H : Finset ℤ)
    (hH : AdmissibleShifts D H) : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ ⌊D⌋₊ := by
  intro h hh
  obtain ⟨hne, habs⟩ := hH h hh
  refine ⟨hne, (Nat.le_floor_iff hD).2 ?_⟩
  have heq : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs h)
  rw [heq]
  exact habs

/-- Apply the ratio-form Hölder estimate to an admissible shift set. -/
theorem admissible_signed_holder_ratio (C D : ℝ) (hD : 0 ≤ D)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (t : ℕ) (ht : 2 ≤ t) (hHnonempty : H.Nonempty)
    (hH : AdmissibleShifts D H) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) * ((2 * (⌊D⌋₊ : ℝ)) / H.card) ^ ((t : ℝ)⁻¹) *
        (Real.exp (C+14) * Real.log (t+1)) := by
  exact signed_holder_ratio C hM H ⌊D⌋₊ t ht hHnonempty
    (admissible_natAbs_bound D hD H hH)

/-- The singleton coverage definition agrees with the single-shift set. -/
theorem singleton_coverage_eq (X Y : ℝ) (h : ℤ) :
    coveredPrimes X Y {h} = coveredBySingleShift X Y h := by
  ext p
  simp [coveredPrimes, coveredBySingleShift]

/-- Bound coverage by the sum of singular factors uniformly in the shift set. -/
theorem coveredPrimes_le_singular_sum (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ H : Finset ℤ,
      (∀ h ∈ H, h ≠ 0) →
      ((coveredPrimes X (X^θ) H).card : ℝ) ≤
        ((16392 / θ^2) * (X^θ) / (Real.log X)^2) *
          ∑ h ∈ H, singularFactor h.natAbs := by
  filter_upwards [real_power_blocks_pair_bound θ hθ] with X hX
  intro H hH
  have hcov : ((coveredPrimes X (X^θ) H).card : ℝ) ≤
      ∑ h ∈ H, ((coveredPrimes X (X^θ) {h}).card : ℝ) := by
    exact_mod_cast card_coveredPrimes_le_sum X (X^θ) H
  calc
    _ ≤ _ := hcov
    _ ≤ ∑ h ∈ H, (16392 / θ^2) * singularFactor h.natAbs * (X^θ) / (Real.log X)^2 := by
      apply Finset.sum_le_sum
      intro h hh
      rw [singleton_coverage_eq]
      exact hX h (hH h hh)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring

/-- Prime supply and coverage force a logarithmic lower bound on the singular sum. -/
theorem coverage_forces_singular_sum (θ c : ℝ) (hθ : 0 < θ) (hc : 0 < c)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ H : Finset ℤ,
      (∀ h ∈ H, h ≠ 0) →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ ((coveredPrimes X (X^θ) H).card : ℝ) →
      c * c₀ * Real.log X ≤ (16392 / θ^2) * ∑ h ∈ H, singularFactor h.natAbs := by
  obtain ⟨c₀, hc₀, hP⟩ := hP
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hP, coveredPrimes_le_singular_sum θ hθ,
    Filter.eventually_ge_atTop (2 : ℝ)] with X hcount hcov hX
  intro H hnonzero hcovered
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hpow : 0 < X^θ := Real.rpow_pos_of_pos hXpos _
  have hscaled := mul_le_mul_of_nonneg_left hcount hc.le
  have hpairs := hcov H hnonzero
  have hineq : c * (c₀ * (X^θ / Real.log X)) ≤
      ((16392 / θ^2) * (X^θ) / (Real.log X)^2) *
        ∑ h ∈ H, singularFactor h.natAbs := (hscaled.trans hcovered).trans hpairs
  have hm := mul_le_mul_of_nonneg_right hineq
    (show 0 ≤ (Real.log X)^2 / X^θ by positivity)
  have hh : (Real.log X)^2 / X^θ * (c * (c₀ * (X^θ / Real.log X))) =
      c * c₀ * Real.log X := by
    field_simp

  have hh2 : (((16392 / θ^2) * (X^θ) / (Real.log X)^2) *
        ∑ h ∈ H, singularFactor h.natAbs) * ((Real.log X)^2 / X^θ) =
      (16392 / θ^2) * ∑ h ∈ H, singularFactor h.natAbs := by
    field_simp

  rw [← hh2] 
  have hh' : c * (c₀ * (X^θ / Real.log X)) * ((Real.log X)^2 / X^θ) =
      c * c₀ * Real.log X := by nlinarith [hh]
  linarith

end PrimeShifts
