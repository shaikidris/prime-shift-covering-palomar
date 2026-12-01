module
public import PrimeShifts.BlockParameters
public import PNTPrimorialRatio
@[expose] public section
open Filter Real Nat PrimeShifts

/-! The PNT+ totient bound for the modulus chosen from the floored radius. -/

/-- The chosen primorial has the required totient bound at the paper's
unfloored double-logarithmic radius scale. -/
theorem chosen_primorial_ratio_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ → ℝ,
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      ∀ᶠ X : ℝ in atTop,
        let u := (⌊D X⌋₊ : ℝ) / Real.log X
        let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
        let w := primorial n
        (w.totient : ℝ) / w ≤ K / Real.log (Real.log (D X / Real.log X)) := by
  obtain ⟨K, hK, hratio⟩ := primorial_cutoff_totient_ratio_upper
  refine ⟨2*K, by positivity, ?_⟩
  intro D hD
  have hfloor := floor_radius_ratio_tendsto D hD
  have hlog := Real.tendsto_log_atTop.comp hD
  have hdouble := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hfloor.eventually hratio,
    hD.eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hlog.eventually (eventually_ge_atTop (2*Real.log 2)),
    hdouble.eventually (eventually_ge_atTop (2*Real.log 2))] with
    X hprim hD2 hlogX hlogratio hdoublelog
  change 2*Real.log 2 ≤ Real.log (D X / Real.log X) at hlogratio
  change 2*Real.log 2 ≤ Real.log (Real.log (D X / Real.log X)) at hdoublelog
  have hlogpos : 0 < Real.log X := by linarith
  have hDlarge : 2 ≤ D X := by
    have hh := (le_div_iff₀ hlogpos).mp hD2
    nlinarith
  have hcomp := floor_radius_loglog_lower (D X) (Real.log X) hDlarge hlogpos hlogratio hdoublelog
  have hg : 0 < Real.log (Real.log (D X / Real.log X)) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hhalf : 0 < Real.log (Real.log (D X / Real.log X))/2 := by positivity
  have hcompare : K / Real.log (Real.log ((⌊D X⌋₊ : ℝ) / Real.log X)) ≤
      K / (Real.log (Real.log (D X / Real.log X))/2) :=
    div_le_div_of_nonneg_left hK.le hhalf hcomp
  have heq : K / (Real.log (Real.log (D X / Real.log X))/2) =
      (2*K) / Real.log (Real.log (D X / Real.log X)) := by ring
  exact hprim.trans (hcompare.trans_eq heq)

#print axioms chosen_primorial_ratio_bound
