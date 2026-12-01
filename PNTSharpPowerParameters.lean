module
public import PNTSharpWindowRounding
public import PrimeShifts.SharpBlockDiagonal
public import PrimeShifts.ChosenModulus
@[expose] public section

open Filter Real Nat PrimeShifts

/-! Concrete parameters for the sharp power-block construction. -/

noncomputable def sharpReducedRadius (D : ℝ → ℝ) (X : ℝ) : ℝ :=
  D X / Real.log (D X / Real.log X)

noncomputable def sharpReducedWidth (D : ℝ → ℝ) (X : ℝ) : ℕ :=
  ⌊sharpReducedRadius D X⌋₊

noncomputable def sharpReducedPrimorial (D : ℝ → ℝ) (X : ℝ) : ℕ :=
  sharpWindowPrimorial (sharpReducedWidth D X) (Real.log X)

/-- The reduced real radius keeps a divergent ratio to `log X`. -/
theorem sharp_reduced_radius_ratio_tendsto (D : ℝ → ℝ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ => sharpReducedRadius D X / Real.log X) atTop atTop := by
  have h := reduced_window_ratio_tendsto.comp hD
  apply h.congr'
  filter_upwards [] with X
  dsimp [sharpReducedRadius]
  ring

/-- The reduced radius is eventually nonnegative and no larger than the
original radius. -/
theorem sharp_reduced_radius_bounds (D : ℝ → ℝ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, 0 ≤ sharpReducedRadius D X ∧ sharpReducedRadius D X ≤ D X := by
  have hlogu := Real.tendsto_log_atTop.comp hD
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hD.eventually (eventually_ge_atTop (1 : ℝ)),
    hlogu.eventually (eventually_ge_atTop (1 : ℝ))] with X hL hu hlogu
  change 1 ≤ Real.log (D X / Real.log X) at hlogu
  have hLpos : 0 < Real.log X := by linarith
  have hDnonneg : 0 ≤ D X := by
    have h := (le_div_iff₀ hLpos).mp hu
    linarith
  dsimp [sharpReducedRadius]
  exact ⟨div_nonneg hDnonneg (by linarith), div_le_self hDnonneg hlogu⟩

/-- The integer window and its primorial satisfy all geometric/admissibility
conditions, uniformly over the paper's radius functions. -/
theorem sharp_reduced_parameters_eventually (θ : ℝ) (D : ℝ → ℝ)
    (hθ : θ ≤ 1) (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop,
      (sharpReducedWidth D X : ℝ) ≤ D X ∧
      (sharpReducedWidth D X : ℝ) ≤ X ^ θ ∧
      2 ≤ sharpReducedPrimorial D X ∧
      sharpReducedPrimorial D X < sharpReducedWidth D X ∧
      sharpReducedPrimorial D X ≤ ⌊X⌋₊ := by
  have hratio := sharp_reduced_radius_ratio_tendsto D hD
  have hbounds := sharp_reduced_radius_bounds D hD
  have hupper' : ∀ᶠ X : ℝ in atTop, sharpReducedRadius D X ≤ X ^ θ := by
    filter_upwards [hbounds, hupper] with X hb hu
    exact hb.2.trans hu
  have hfits := chosen_modulus_fits_eventually θ 0 1 (sharpReducedRadius D)
    hθ (by norm_num) (by norm_num) hupper' hratio
  filter_upwards [hbounds, hupper, hfits] with X hb hu hf
  have hd : (sharpReducedWidth D X : ℝ) ≤ D X :=
    (Nat.floor_le hb.1).trans hb.2
  have hdY : (sharpReducedWidth D X : ℝ) ≤ X ^ θ := hd.trans hu
  have hf' : 2 ≤ sharpReducedPrimorial D X ∧
      sharpReducedPrimorial D X < sharpReducedWidth D X ∧
      sharpReducedPrimorial D X ≤ ⌊X⌋₊ := by
    simpa [sharpReducedPrimorial, sharpWindowPrimorial, sharpReducedWidth] using
      (show 2 ≤ primorial ⌊Real.log ((⌊sharpReducedRadius D X⌋₊ : ℝ) / Real.log X) /
          (4 * Real.log 4)⌋₊ ∧
        primorial ⌊Real.log ((⌊sharpReducedRadius D X⌋₊ : ℝ) / Real.log X) /
          (4 * Real.log 4)⌋₊ < ⌊sharpReducedRadius D X⌋₊ ∧
        primorial ⌊Real.log ((⌊sharpReducedRadius D X⌋₊ : ℝ) / Real.log X) /
          (4 * Real.log 4)⌋₊ ≤ ⌊X⌋₊ from ⟨hf.1, hf.2.1, hf.2.2.1⟩)
  exact ⟨hd, hdY, hf'⟩

/-- The actual reduced window satisfies the power-block diagonal condition. -/
theorem sharp_reduced_power_diagonal_eventually (θ c ε : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : c < 1) (hε : 0 < ε)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop,
      ((Finset.Ico (sharpBlockStart X)
        (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ) *
        ((sharpReducedPrimorial D X).totient : ℝ) ≤
      ε * (sharpReducedWidth D X : ℝ) *
        (⌊(1 - c) * ((primesInBlock X (X ^ θ)).card : ℝ)⌋₊ : ℝ) := by
  have hdiv := floor_radius_ratio_tendsto (sharpReducedRadius D)
    (sharp_reduced_radius_ratio_tendsto D hD)
  have hparams := sharp_reduced_parameters_eventually θ D hθ1 hupper hD
  have hdY : ∀ᶠ X : ℝ in atTop, (sharpReducedWidth D X : ℝ) ≤ X ^ θ := by
    filter_upwards [hparams] with X hX
    exact hX.2.1
  simpa only [sharpReducedWidth, sharpReducedPrimorial] using
    sharp_power_block_diagonal_eventually θ c ε (sharpReducedWidth D)
      hθ hc hε hsupply hdiv hdY

/-- Under the paper's prime-supply hypothesis, the selected rounded window
and primorial eventually produce the finite explicit fraction-cover budget. -/
theorem sharp_reduced_power_cover_eventually (θ c ε : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hsupply : ShortIntervalPrimeSupply θ)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X (X ^ θ)).card : ℝ) /
          (⌊(1 - c) * ((primesInBlock X (X ^ θ)).card : ℝ)⌋₊ : ℝ) - 1) *
          (((Finset.Ico (sharpBlockStart X)
            (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ) *
              (sharpReducedPrimorial D X).totient)) /
        (((primesInBlock X (X ^ θ)).card : ℝ) *
          ((1 - ε) * sharpReducedPrimorial D X)) + 1 := by
  have hN := prime_supply_block_count_tendsto θ hθ hsupply
  have hNscaled : Tendsto (fun X : ℝ => (1 - c) *
      ((primesInBlock X (X ^ θ)).card : ℝ)) atTop atTop :=
    hN.const_mul_atTop (by linarith)
  have hparams := sharp_reduced_parameters_eventually θ D hθ1 hupper hD
  have hdiag := sharp_reduced_power_diagonal_eventually θ c ε D hθ hθ1 hc1 hε hsupply hupper hD
  filter_upwards [hparams, hdiag, hN.eventually (eventually_gt_atTop 0),
    hNscaled.eventually (eventually_ge_atTop 1)] with X hp hd hn hnscaled
  have hP : 0 < (primesInBlock X (X ^ θ)).card := by exact_mod_cast hn
  have hY : 0 ≤ X ^ θ := le_trans (by positivity : (0 : ℝ) ≤ sharpReducedWidth D X) hp.2.1
  have hlarge : ∀ p ∈ primesInBlock X (X ^ θ), sharpReducedPrimorial D X < p :=
    prime_block_above_modulus X (X ^ θ) (sharpReducedPrimorial D X) hp.2.2.2.2
  exact prime_moving_window_rounded_fraction_budget X (X ^ θ) (D X) c
    (sharpBlockStart X) (sharpBlockEnd X (X ^ θ)) (sharpReducedWidth D X)
    (sharpReducedPrimorial D X) ε hc0 hc1 hP hnscaled (by omega) hp.2.2.2.1
    hε.le hε1 hp.1 (sharp_block_primes_inside X (X ^ θ) hY) hlarge hd

#print axioms sharp_reduced_radius_ratio_tendsto
#print axioms sharp_reduced_radius_bounds
#print axioms sharp_reduced_parameters_eventually
#print axioms sharp_reduced_power_diagonal_eventually
#print axioms sharp_reduced_power_cover_eventually
