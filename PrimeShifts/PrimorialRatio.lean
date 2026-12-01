module
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Euler-product identities needed for the primorial parameter. -/

namespace PrimeShifts
open Finset Nat

/-- Euler's totient product, expressed over the primes up to the primorial
cutoff in the real numbers. -/
theorem primorial_totient_product (n : ℕ) :
    ((primorial n).totient : ℝ) = (primorial n : ℝ) *
      ∏ p ∈ primesLE n, (1 - (1 : ℝ) / p) := by
  have h := Nat.totient_eq_mul_prod_factors (primorial n)
  rw [primeFactors_primorial] at h
  have hc := congrArg (fun x : ℚ => (x : ℝ)) h
  push_cast at hc
  simpa only [one_div] using hc

/-- The totient-to-primorial ratio is the same Euler product. -/
theorem primorial_totient_div (n : ℕ) :
    ((primorial n).totient : ℝ) / (primorial n : ℝ) =
      ∏ p ∈ primesLE n, (1 - (1 : ℝ) / p) := by
  have hp : (primorial n : ℝ) ≠ 0 := by exact_mod_cast (primorial_ne_zero n)
  rw [primorial_totient_product, mul_comm, mul_div_cancel_right₀ _ hp]

/-- A conservative logarithmic cutoff makes the square of the primorial no
larger than the available ratio `u`. -/
theorem primorial_log_cutoff_sq_le (u : ℝ) (hu : 1 ≤ u) :
    let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
    (primorial n : ℝ)^2 ≤ u := by
  let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hfloor : (n : ℝ) ≤ Real.log u / (4 * Real.log 4) :=
    Nat.floor_le (div_nonneg hlogu (by positivity))
  have hbound : (primorial n : ℝ) ≤ (4 : ℝ)^n := by
    exact_mod_cast primorial_le_four_pow n
  have hprim : 0 < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hlogbound : Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ)^n) :=
    Real.log_le_log hprim hbound
  rw [Real.log_pow] at hlogbound
  have hnlog : (n : ℝ) * Real.log 4 ≤ Real.log u / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * Real.log 4 by positivity)).mp hfloor
    nlinarith
  have hsqlog : Real.log ((primorial n : ℝ)^2) ≤ Real.log u := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith
  exact (Real.log_le_log_iff (by positivity : 0 < (primorial n : ℝ)^2)
    (lt_of_lt_of_le (by norm_num) hu)).mp hsqlog

/-- The conservative cutoff still has size at least a constant multiple of
`log u`, so it retains the double-logarithmic gain. -/
theorem primorial_log_cutoff_lower (u : ℝ) (hu : 8 * Real.log 4 ≤ Real.log u) :
    Real.log u / (8 * Real.log 4) ≤
      (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hden : 0 < 4 * Real.log 4 := by positivity
  have hratio : 2 ≤ Real.log u / (4 * Real.log 4) := by
    apply (le_div_iff₀ hden).2
    nlinarith
  have hfloor := Nat.lt_floor_add_one (Real.log u / (4 * Real.log 4))
  have heq : Real.log u / (8 * Real.log 4) =
      (Real.log u / (4 * Real.log 4)) / 2 := by field_simp; ring
  rw [heq]
  linarith

/-- The logarithm of the cutoff is at least half of `log (log u)` once `u`
is large enough. -/
theorem primorial_log_cutoff_log_lower (u : ℝ)
    (hu : 8 * Real.log 4 ≤ Real.log u)
    (hlarge : 2 * Real.log (8 * Real.log 4) ≤ Real.log (Real.log u)) :
    Real.log (Real.log u) / 2 ≤
      Real.log (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogu : 0 < Real.log u := by nlinarith
  have hden : 0 < 8 * Real.log 4 := by positivity
  have hfloor := primorial_log_cutoff_lower u hu
  have hlog := Real.log_le_log (div_pos hlogu hden) hfloor
  rw [Real.log_div (ne_of_gt hlogu) (ne_of_gt hden)] at hlog
  linarith

/-- The real-valued cutoff tends to infinity with the available ratio. -/
theorem primorial_log_cutoff_tendsto :
    Filter.Tendsto (fun u : ℝ => (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ))
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hden : 0 < 8 * Real.log 4 := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop ((8 * Real.log 4) * max B 1))] with u hu
  have hmax : 1 ≤ max B 1 := le_max_right _ _
  have hbase : 8 * Real.log 4 ≤ Real.log u := by nlinarith
  have hcut := primorial_log_cutoff_lower u hbase
  have hb : B ≤ Real.log u / (8 * Real.log 4) := by
    apply (le_div_iff₀ hden).2
    have := le_max_left B (1 : ℝ)
    nlinarith
  exact hb.trans hcut

end PrimeShifts
