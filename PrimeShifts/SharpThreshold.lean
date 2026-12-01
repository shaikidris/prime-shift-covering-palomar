module
public import PrimeShifts.SharpBudget
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Rounding the uncovered fraction in the sharp shift budget. -/

namespace PrimeShifts
open Filter Finset
open scoped Topology

/-- The floored stopping threshold retains its prescribed fraction of a
population tending to infinity. -/
theorem sharp_threshold_fraction_tendsto {α : Type*} {l : Filter α}
    (N : α → ℝ) (c : ℝ) (hc : c < 1) (hN : Tendsto N l atTop) :
    Tendsto (fun x => (⌊(1 - c) * N x⌋₊ : ℝ) / N x) l (𝓝 (1 - c)) := by
  have ha : 0 < 1 - c := by linarith
  have hscale : Tendsto (fun x => (1 - c) * N x) l atTop := hN.const_mul_atTop ha
  have hratio := tendsto_nat_floor_div_atTop.comp hscale
  have hmul := hratio.mul_const (1 - c)
  simp only [one_mul] at hmul
  apply hmul.congr'
  filter_upwards [hN.eventually (eventually_ne_atTop 0)] with x hx
  have ha0 : 1 - c ≠ 0 := ne_of_gt ha
  simp only [Function.comp_apply]
  field_simp

/-- The reciprocal-potential factor converges to `c/(1-c)`, including the
integer rounding in the stopping threshold. -/
theorem sharp_threshold_potential_tendsto {α : Type*} {l : Filter α}
    (N : α → ℝ) (c : ℝ) (hc : c < 1) (hN : Tendsto N l atTop) :
    Tendsto (fun x => N x / (⌊(1 - c) * N x⌋₊ : ℝ) - 1)
      l (𝓝 (c / (1 - c))) := by
  have ha : 1 - c ≠ 0 := ne_of_gt (show 0 < 1 - c by linarith)
  have hratio := sharp_threshold_fraction_tendsto N c hc hN
  have hlim := (hratio.inv₀ ha).sub_const 1
  have hconstant : (1 - c)⁻¹ - 1 = c / (1 - c) := by field_simp; ring
  rw [hconstant] at hlim
  apply hlim.congr'
  filter_upwards [] with x
  rw [inv_div]

/-- The rounded threshold never exceeds the allowed uncovered mass. -/
theorem sharp_threshold_covers_fraction (N c : ℝ) (hN : 0 ≤ N) (hc : c ≤ 1) :
    c * N + (⌊(1 - c) * N⌋₊ : ℝ) ≤ N := by
  have hfloor := Nat.floor_le (mul_nonneg (show 0 ≤ 1 - c by linarith) hN)
  nlinarith

/-- For a growing population, the rounded threshold is eventually
positive, lies below the population, and leaves the requested fraction. -/
theorem sharp_threshold_eventually_valid {α : Type*} {l : Filter α}
    (N : α → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hN : Tendsto N l atTop) :
    ∀ᶠ x in l, 0 < ⌊(1 - c) * N x⌋₊ ∧
      (⌊(1 - c) * N x⌋₊ : ℝ) ≤ N x ∧
      c * N x + (⌊(1 - c) * N x⌋₊ : ℝ) ≤ N x := by
  have ha : 0 < 1 - c := by linarith
  have hscale : Tendsto (fun x => (1 - c) * N x) l atTop := hN.const_mul_atTop ha
  filter_upwards [hN.eventually (eventually_ge_atTop (0 : ℝ)),
    hscale.eventually (eventually_ge_atTop (1 : ℝ))] with x hNx hs
  have ht : 0 < ⌊(1 - c) * N x⌋₊ := by
    have hh : 1 ≤ ⌊(1 - c) * N x⌋₊ := Nat.le_floor (by simpa using hs)
    omega
  have hfrac := sharp_threshold_covers_fraction (N x) c hNx hc1.le
  exact ⟨ht, by nlinarith [mul_nonneg hc0 hNx], hfrac⟩

/-- The finite fraction-cover theorem with its stopping threshold fixed to
`floor ((1-c) |P|)`, ready for the remaining parameter asymptotics. -/
theorem prime_moving_window_rounded_fraction_budget (X Y D c : ℝ) (a b : ℤ)
    (d w : ℕ) (ε : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hP : 0 < (primesInBlock X Y).card)
    (hlargeN : 1 ≤ (1 - c) * ((primesInBlock X Y).card : ℝ))
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * (⌊(1 - c) * ((primesInBlock X Y).card : ℝ)⌋₊ : ℝ)) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ (coveredPrimesInBlock X Y H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) /
          (⌊(1 - c) * ((primesInBlock X Y).card : ℝ)⌋₊ : ℝ) - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  let N : ℕ := (primesInBlock X Y).card
  let T : ℕ := ⌊(1 - c) * (N : ℝ)⌋₊
  have ht : 0 < T := by
    have hle : 1 ≤ T := Nat.le_floor (by simpa [N] using hlargeN)
    omega
  have hfrac : c * (N : ℝ) + T ≤ N :=
    sharp_threshold_covers_fraction N c (by positivity) hc1.le
  have htNreal : (T : ℝ) ≤ N := by nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ N by positivity)]
  have htN : T ≤ N := by exact_mod_cast htNreal
  apply prime_moving_window_fraction_explicit_budget X Y D c a b d w T ε
    hP ht (by simpa [N] using htN) hw hwd hε hε1 hD hPbounds hlarge
    (by simpa [T, N] using hsmall) (by simpa [N] using hfrac)

end PrimeShifts
