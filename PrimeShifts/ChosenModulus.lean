module
public import PrimeShifts.BlockParameters
public import PrimeShifts.PrimorialRatio
@[expose] public section

/-! Eventual geometric and diagonal conditions for the chosen primorial. -/

namespace PrimeShifts
open Filter Nat

/-- The conservative primorial chosen from the floored radius eventually fits
the block and satisfies the diagonal smallness condition. -/
theorem chosen_modulus_fits_eventually (θ c lam : ℝ) (D : ℝ → ℝ)
    (hθ : θ ≤ 1) (hc : c < 1) (hlam : 0 < lam)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (hratio : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop,
      let u := (⌊D X⌋₊ : ℝ) / Real.log X
      let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
      let w := primorial n
      2 ≤ w ∧ w < ⌊D X⌋₊ ∧ w ≤ ⌊X⌋₊ ∧
        12 * Real.log X * w ≤ (1-c)^2 * lam * (⌊D X⌋₊ : ℝ) := by
  let A : ℝ := (12 / ((1-c)^2 * lam))^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfloor := floor_radius_ratio_tendsto D hratio
  have hn := primorial_log_cutoff_tendsto.comp hfloor
  filter_upwards [admissible_radius_eventually θ D hθ hupper hratio,
    hfloor.eventually (eventually_ge_atTop (max A 1)),
    hn.eventually (eventually_ge_atTop (2 : ℝ))] with X hX hu hn
  obtain ⟨hX2, hlog, hD2, hDX, hDX', hratio1, hlograt, hdoublelog⟩ := hX
  let u : ℝ := (⌊D X⌋₊ : ℝ) / Real.log X
  let n : ℕ := ⌊Real.log u / (4 * Real.log 4)⌋₊
  let w : ℕ := primorial n
  have hu1 : 1 ≤ u := (le_max_right A 1).trans hu
  have huA : A ≤ u := (le_max_left A 1).trans hu
  have hnR : (2 : ℝ) ≤ n := by exact hn
  have hn2 : 2 ≤ n := by exact_mod_cast hnR
  have hw2 : 2 ≤ w := by
    have hh := primorial_mono hn2
    simpa only [primorial_two] using hh
  have hsq : (w : ℝ)^2 ≤ u := primorial_log_cutoff_sq_le u hu1
  have hfits := modulus_from_square_fits X (D X) w hw2 (by linarith) hDX' hlog hsq
  have hlogpos : 0 < Real.log X := by linarith
  have hsq' : (w : ℝ)^2 * Real.log X ≤ (⌊D X⌋₊ : ℝ) :=
    (le_div_iff₀ hlogpos).mp hsq
  have hlarge : A * Real.log X ≤ (⌊D X⌋₊ : ℝ) :=
    (le_div_iff₀ hlogpos).mp huA
  have hsmall := diagonal_smallness_from_square_bounds (⌊D X⌋₊ : ℝ) (Real.log X) w lam (1-c)
    hlogpos.le hlam (by linarith) hsq' hlarge
  exact ⟨hw2, hfits.1, hfits.2, hsmall⟩

end PrimeShifts
