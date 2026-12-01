module
public import PrimeShifts.PrimePairCutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! Uniform asymptotic absorption of the prime-pair sieve error. -/

namespace PrimeShifts
open Filter Asymptotics

/-- The real square-root error is eventually at most the main scale. -/
theorem sqrt_log_error_eventually : ∀ᶠ x : ℝ in atTop,
    18 * Real.sqrt x ≤ x / (Real.log x)^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := (1/2 : ℝ)) (by norm_num)).bound (show (0 : ℝ) < 1/18 by norm_num)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqrt2 : (Real.sqrt x)^2 = x := Real.sq_sqrt hx0
  have hraw : |(Real.log x)^2| ≤ (1/18 : ℝ) * Real.sqrt x := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg hsqrt] using hx
  have hh : (Real.log x)^2 ≤ (1/18 : ℝ) * Real.sqrt x := by
    simpa only [abs_of_nonneg (sq_nonneg (Real.log x))] using hraw
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).2
  nlinarith

/-- The same absorption for natural block lengths. -/
theorem nat_sqrt_error_eventually : ∀ᶠ L : ℕ in atTop,
    18 * (Nat.sqrt L : ℝ) ≤ (L : ℝ) / (Real.log (L : ℝ))^2 := by
  have h := (tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop).eventually
    sqrt_log_error_eventually
  filter_upwards [h] with L hL
  exact (mul_le_mul_of_nonneg_left (Real.nat_sqrt_le_real_sqrt (a := L)) (by norm_num)).trans hL

/-- Uniform positive even-shift bound for all large natural block lengths. -/
theorem prime_pair_eventual_uniform : ∀ᶠ L : ℕ in atTop,
    ∀ A k : ℕ, Even k → k ≠ 0 →
      (({n ∈ Finset.Ico A (A+L) | n.Prime ∧ (n+k).Prime}.card : ℕ) : ℝ) ≤
        2049 * singularFactor k * L / (Real.log (L : ℝ))^2 := by
  filter_upwards [nat_sqrt_error_eventually, eventually_ge_atTop (2 : ℕ)] with L herr hL
  intro A k hk hk0
  have hp := prime_pair_cutoff_bound A (A+L) k hk hk0 (by omega)
  simp only [Nat.add_sub_cancel_left] at hp
  have hF := one_le_singularFactor k
  have hterm : 0 ≤ (L : ℝ) / (Real.log (L : ℝ))^2 := by positivity
  have hfac := mul_le_mul_of_nonneg_right hF hterm
  simp only [div_eq_mul_inv] at hp herr hfac ⊢
  nlinarith

/-- Uniform negative even-shift bound for all large natural block lengths. -/
theorem prime_pair_negative_eventual_uniform : ∀ᶠ L : ℕ in atTop,
    ∀ A k : ℕ, Even k → k ≠ 0 →
      (({n ∈ Finset.Ico A (A+L) | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
        2049 * singularFactor k * L / (Real.log (L : ℝ))^2 := by
  filter_upwards [nat_sqrt_error_eventually, eventually_ge_atTop (2 : ℕ)] with L herr hL
  intro A k hk hk0
  have hp := prime_pair_negative_cutoff_bound A (A+L) k hk hk0 (by omega)
  simp only [Nat.add_sub_cancel_left] at hp
  have hF := one_le_singularFactor k
  have hterm : 0 ≤ (L : ℝ) / (Real.log (L : ℝ))^2 := by positivity
  have hfac := mul_le_mul_of_nonneg_right hF hterm
  simp only [div_eq_mul_inv] at hp herr hfac ⊢
  nlinarith

end PrimeShifts
