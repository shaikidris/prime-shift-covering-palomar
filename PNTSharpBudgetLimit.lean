module
public import PNTSharpPowerParameters
public import PrimeShifts.SharpGeometryLimit
public import PrimeShifts.SharpBudgetComparison
@[expose] public section

open Filter Asymptotics Real Nat PrimeShifts
open scoped Topology

/-! Asymptotic factors in the sharp fraction-cover budget. -/

/-- The selected integer window remains negligible relative to a power
block. -/
theorem sharp_reduced_width_block_fraction_tendsto (θ : ℝ) (D : ℝ → ℝ)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ => (sharpReducedWidth D X : ℝ) / X ^ θ) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun X => D X / Real.log X
  have hbounds := sharp_reduced_radius_bounds D hD
  have hscale : ∀ᶠ X : ℝ in atTop, 0 ≤ D X ∧ 0 < X ^ θ ∧ D X ≤ X ^ θ := by
    filter_upwards [hbounds, hupper, eventually_gt_atTop (0 : ℝ)] with X hb hu hx
    exact ⟨le_trans hb.1 hb.2, Real.rpow_pos_of_pos hx θ, hu⟩
  have h := rounded_reduced_window_block_fraction_tendsto D (fun X => X ^ θ) u hD hscale
  simpa only [sharpReducedWidth, sharpReducedRadius] using h

/-- The common support for the chosen rounded windows has asymptotic length
`X^θ`, including both endpoint-rounding errors. -/
theorem sharp_reduced_support_ratio_tendsto (θ : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ =>
      ((Finset.Ico (sharpBlockStart X)
        (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ) / X ^ θ)
      atTop (𝓝 1) := by
  exact sharp_window_support_ratio_tendsto id (fun X : ℝ => X ^ θ) (sharpReducedWidth D)
    (tendsto_rpow_atTop hθ) (sharp_reduced_width_block_fraction_tendsto θ D hupper hD)
    (eventually_ge_atTop 0)

/-- The totient ratio, normalized by the original double-logarithmic scale,
converges to the exact Mertens constant. -/
theorem sharp_reduced_totient_normalized_tendsto (D : ℝ → ℝ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ =>
      ((sharpReducedPrimorial D X).totient : ℝ) / (sharpReducedPrimorial D X : ℝ) *
        Real.log (Real.log (D X / Real.log X)))
      atTop (𝓝 (Real.exp (-eulerMascheroniConstant))) := by
  let u : ℝ → ℝ := fun X => D X / Real.log X
  let k : ℝ := Real.exp (-eulerMascheroniConstant)
  have hk : 0 < k := by dsimp [k]; positivity
  have hwidth : ∀ᶠ X : ℝ in atTop,
      sharpReducedWidth D X = ⌊Real.log X * (u X / Real.log (u X))⌋₊ := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ne_atTop 0)] with X hL
    dsimp [sharpReducedWidth, sharpReducedRadius, u]
    congr 1
    field_simp
  have hM := rounded_reduced_window_primorial_ratio Real.log u Real.tendsto_log_atTop hD
  have hM' : (fun X : ℝ => ((sharpReducedPrimorial D X).totient : ℝ) /
      (sharpReducedPrimorial D X : ℝ)) ~[atTop]
      (fun X => k / Real.log (Real.log (u X))) := by
    apply hM.congr_left
    filter_upwards [hwidth] with X hw
    dsimp [sharpReducedPrimorial, sharpWindowPrimorial, k]
    rw [hw]
  have hg : Tendsto (fun X : ℝ => Real.log (Real.log (u X))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hD)
  have hden : ∀ᶠ X : ℝ in atTop, k / Real.log (Real.log (u X)) ≠ 0 := by
    filter_upwards [hg.eventually (eventually_ne_atTop 0)] with X hx
    exact div_ne_zero (ne_of_gt hk) hx
  have hratio := (isEquivalent_iff_tendsto_one hden).mp hM'
  have hlimit := hratio.mul_const k
  simp only [one_mul] at hlimit
  apply hlimit.congr'
  filter_upwards [hg.eventually (eventually_ne_atTop 0)] with X hgX
  have hw : (sharpReducedPrimorial D X : ℝ) ≠ 0 := by
    dsimp [sharpReducedPrimorial, sharpWindowPrimorial]
    exact_mod_cast primorial_ne_zero _
  dsimp [u, k] at *
  field_simp

/-- The extra one shift from rounding is negligible at the paper's
`log X / log log(D/log X)` budget scale. -/
theorem sharp_budget_rounding_normalized_tendsto (θ : ℝ) (D : ℝ → ℝ)
    (hθ : θ ≤ 1) (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ => Real.log (Real.log (D X / Real.log X)) / Real.log X)
      atTop (𝓝 0) := by
  have hlittle : (fun X : ℝ => Real.log (Real.log X)) =o[atTop] Real.log := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hzero := hlittle.tendsto_div_nhds_zero
  have hparams := admissible_radius_eventually θ D hθ hupper hD
  have hlogu := Real.tendsto_log_atTop.comp hD
  apply squeeze_zero' ?_ ?_ hzero
  · filter_upwards [hparams, hlogu.eventually (eventually_ge_atTop (1 : ℝ))] with X hp hu
    change 1 ≤ Real.log (D X / Real.log X) at hu
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith [hp.2.1])
  · filter_upwards [hparams, hlogu.eventually (eventually_ge_atTop (1 : ℝ))] with X hp hu
    change 1 ≤ Real.log (D X / Real.log X) at hu
    obtain ⟨hX, hL, hDpos, hDY, hDX, hratio, hlograt, hdouble⟩ := hp
    have hu0 : 0 < D X / Real.log X := by positivity
    have huX : D X / Real.log X ≤ X :=
      (div_le_self (by linarith : 0 ≤ D X) hL).trans hDX
    have hlogle := Real.log_le_log hu0 huX
    have hgle := Real.log_le_log (show 0 < Real.log (D X / Real.log X) by linarith) hlogle
    exact div_le_div_of_nonneg_right hgle (by linarith)

/-- For fixed positive slack in the diagonal estimate and the prime-supply
constant, the explicit fraction-cover budget has the corresponding sharp
coefficient. -/
theorem sharp_reduced_power_cover_with_slack (θ c ε lam δ : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam) (hδ : 0 < δ)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hquant : ∀ᶠ X : ℝ in atTop, lam * X ^ θ ≤
      ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (c / (1 - c) * Real.exp (-eulerMascheroniConstant) / (lam * (1 - ε)) + δ) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  let N : ℝ → ℝ := fun X => ((primesInBlock X (X ^ θ)).card : ℝ)
  let T : ℝ → ℝ := fun X => (⌊(1 - c) * N X⌋₊ : ℝ)
  let S : ℝ → ℝ := fun X => ((Finset.Ico (sharpBlockStart X)
    (sharpBlockEnd X (X ^ θ) + (sharpReducedWidth D X : ℤ))).card : ℝ)
  let W : ℝ → ℝ := fun X => sharpReducedPrimorial D X
  let Phi : ℝ → ℝ := fun X => (sharpReducedPrimorial D X).totient
  let g : ℝ → ℝ := fun X => Real.log (Real.log (D X / Real.log X))
  let k : ℝ := Real.exp (-eulerMascheroniConstant)
  let bound : ℝ := c / (1 - c) * k / (lam * (1 - ε))
  have hN := prime_supply_block_count_tendsto θ hθ hsupply
  have hp := sharp_threshold_potential_tendsto N c hc1 hN
  have hs := sharp_reduced_support_ratio_tendsto θ D hθ hupper hD
  have hw := sharp_reduced_totient_normalized_tendsto D hD
  have hr := sharp_budget_rounding_normalized_tendsto θ D hθ1 hupper hD
  have hproduct : Tendsto (fun X : ℝ =>
      ((N X / T X - 1) * (S X / X ^ θ) * ((Phi X / W X) * g X)) /
        (lam * (1 - ε)) + g X / Real.log X) atTop (𝓝 bound) := by
    have h := (((hp.mul hs).mul hw).div_const (lam * (1 - ε))).add hr
    simpa [N, T, S, W, Phi, g, k, bound] using h
  have hnear := hproduct.eventually (gt_mem_nhds (show bound < bound + δ by linarith))
  have hcover := sharp_reduced_power_cover_eventually θ c ε D hθ hθ1 hc0 hc1
    hε hε1 hsupply hupper hD
  have hvalid := sharp_threshold_eventually_valid N c hc0 hc1 hN
  have hg : Tendsto g atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hD)
  filter_upwards [hnear, hcover, hvalid, hquant,
    hN.eventually (eventually_gt_atTop (0 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hg.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℝ)] with
    X hnear hcover hv hsup hn hL hgX hX
  obtain ⟨H, hH, hfrac, hbudget⟩ := hcover
  have hT : 0 < T X := by dsimp [T]; exact_mod_cast hv.1
  have hTN : T X ≤ N X := hv.2.1
  have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  have hW : 0 < W X := by
    dsimp [W, sharpReducedPrimorial, sharpWindowPrimorial]
    exact_mod_cast primorial_pos _
  have hS : 0 ≤ S X := by dsimp [S]; positivity
  have hφ : 0 ≤ Phi X := by dsimp [Phi]; positivity
  have hcompare := sharp_budget_normalized_le (N X) (T X) (S X) (Phi X) (W X)
    (X ^ θ) (Real.log X) (g X) ε lam hn hT hTN hS hφ hW hY hL hgX.le hε1 hlam hsup
  have hfactor : 0 < g X / Real.log X := div_pos hgX hL
  have hmult := mul_le_mul_of_nonneg_right hbudget hfactor.le
  change (H.card : ℝ) * (g X / Real.log X) ≤
    (((N X / T X - 1) * (S X * Phi X)) / (N X * ((1 - ε) * W X)) + 1) *
      (g X / Real.log X) at hmult
  have hnorm : (H.card : ℝ) * (g X / Real.log X) ≤ bound + δ :=
    hmult.trans (hcompare.trans hnear.le)
  have hquot := (le_div_iff₀ hfactor).2 hnorm
  refine ⟨H, hH, hfrac, ?_⟩
  have heq : (bound + δ) / (g X / Real.log X) =
      (bound + δ) * Real.log X / g X := by field_simp
  simpa [heq, bound, k, g] using hquot

/-- The sharp coefficient for the prime-supply condition `|P| ≥
 (lam+o(1)) X^θ/log X`, expressed without an unspecified little-o term. -/
theorem sharp_reduced_power_cover_coefficient (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η) (hsupply : ShortIntervalPrimeSupply θ)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  let K : ℝ := c / (1 - c) * Real.exp (-eulerMascheroniConstant)
  let B : ℝ := K / lam
  let ε : ℝ := min (1 / 4) (η / (8 * (B + 1)))
  let lam₀ : ℝ := lam / (1 + ε)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεq : ε ≤ 1 / 4 := min_le_left _ _
  have hεsmall : ε ≤ η / (8 * (B + 1)) := min_le_right _ _
  have hε1 : ε < 1 := by linarith
  have hlam₀ : 0 < lam₀ := by dsimp [lam₀]; positivity
  have hlamlt : lam₀ < lam := by
    dsimp [lam₀]
    apply (div_lt_iff₀ (by positivity : 0 < 1 + ε)).2
    nlinarith
  have hratio : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
    apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).2
    nlinarith [sq_nonneg ε, mul_nonneg hε.le (show 0 ≤ 1 - 2 * ε by linarith)]
  have hεbudget : 8 * ε * (B + 1) ≤ η := by
    have h := (le_div_iff₀ (show 0 < 8 * (B + 1) by positivity)).mp hεsmall
    nlinarith
  have hcoef : K / (lam₀ * (1 - ε)) ≤ B + η / 2 := by
    have hscale := mul_le_mul_of_nonneg_left hratio hB
    have heq : K / (lam₀ * (1 - ε)) = B * ((1 + ε) / (1 - ε)) := by
      dsimp [B, lam₀]
      field_simp
    rw [heq]
    nlinarith
  have hslack := sharp_reduced_power_cover_with_slack θ c ε lam₀ (η / 2) D
    hθ hθ1 hc0 hc1 hε hε1 hlam₀ (by linarith) hsupply
    (hquant lam₀ hlam₀ hlamlt) hupper hD
  have hL := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hg := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hD)).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hslack, hL, hg] with X hcover hlog hgX
  obtain ⟨H, hH, hcover, hsize⟩ := hcover
  refine ⟨H, hH, hcover, ?_⟩
  have hfactor : 0 ≤ Real.log X / Real.log (Real.log (D X / Real.log X)) :=
    div_nonneg hlog.le hgX.le
  have hbound : K / (lam₀ * (1 - ε)) + η / 2 ≤ B + η := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hbound hfactor
  have hmatch : B = Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) := by
    dsimp [B, K]
    field_simp
  change (H.card : ℝ) ≤ (K / (lam₀ * (1 - ε)) + η / 2) *
    Real.log X / Real.log (Real.log (D X / Real.log X)) at hsize
  rw [← hmatch]
  exact hsize.trans (by simpa [div_eq_mul_inv, mul_assoc] using hscaled)

/-- The paper's coefficient assertion, with its `(lam+o(1))` prime-supply
assumption stated as eventual bounds for every smaller positive constant. -/
theorem sharp_prime_fraction_coefficient (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  have hsupply : ShortIntervalPrimeSupply θ := by
    refine ⟨lam / 2, by positivity, ?_⟩
    filter_upwards [hquant (lam / 2) (by positivity) (by linarith),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with X hq hL
    have hdiv : (lam / 2) * (X ^ θ / Real.log X) =
        ((lam / 2) * X ^ θ) / Real.log X := by ring
    rw [hdiv]
    exact (div_le_iff₀ hL).2 hq
  exact sharp_reduced_power_cover_coefficient θ c lam η D hθ hθ1 hc0 hc1 hlam hη
    hsupply hquant hupper hD

#print axioms sharp_reduced_width_block_fraction_tendsto
#print axioms sharp_reduced_support_ratio_tendsto
#print axioms sharp_reduced_totient_normalized_tendsto
#print axioms sharp_budget_rounding_normalized_tendsto
#print axioms sharp_reduced_power_cover_with_slack
#print axioms sharp_reduced_power_cover_coefficient
#print axioms sharp_prime_fraction_coefficient
