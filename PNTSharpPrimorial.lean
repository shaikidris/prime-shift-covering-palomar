module
public import PNTPrimorialRatio
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
@[expose] public section

open Filter Asymptotics Real Nat PrimeShifts

/-! The exact Mertens constant for the existing conservative cutoff. -/

/-- Taking the logarithm of the cutoff does not change the leading
double-logarithmic scale. -/
theorem primorial_cutoff_log_isEquivalent :
    (fun u : ℝ => Real.log (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ))
      ~[atTop] (fun u => Real.log (Real.log u)) := by
  let K : ℝ := 4 * Real.log 4
  have hK : 0 < K := by dsimp [K]; positivity
  have hscale : Tendsto (fun u : ℝ => Real.log u / K) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const hK
  have hfloor : (fun u : ℝ => (⌊Real.log u / K⌋₊ : ℝ))
      ~[atTop] (fun u => Real.log u / K) := by
    exact (Asymptotics.isEquivalent_nat_floor (R := ℝ)).comp_tendsto hscale
  have hfloorlog := hfloor.log hscale
  have hloglog : Tendsto (fun u : ℝ => Real.log (Real.log u)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hnorm := tendsto_norm_atTop_atTop.comp hloglog
  have hadd : (fun u : ℝ => Real.log (Real.log u) + (-Real.log K))
      ~[atTop] (fun u => Real.log (Real.log u)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop hnorm
  have hlogscale : (fun u : ℝ => Real.log (Real.log u / K))
      ~[atTop] (fun u => Real.log (Real.log u)) := by
    apply hadd.congr_left
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ne_atTop 0)] with u hu
    rw [Real.log_div hu (ne_of_gt hK)]
    ring
  exact hfloorlog.trans hlogscale

/-- The conservative cutoff preserves the exact Mertens constant, not only
the order-of-magnitude bound used by the initial theorem roots. -/
theorem primorial_cutoff_totient_ratio_asymptotic :
    (fun u : ℝ =>
      ((primorial ⌊Real.log u / (4 * Real.log 4)⌋₊).totient : ℝ) /
        (primorial ⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ))
      ~[atTop] (fun u => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log u)) := by
  have hM := primorial_totient_ratio_asymptotic.comp_tendsto primorial_log_cutoff_tendsto
  have hlog := primorial_cutoff_log_isEquivalent
  have hconst : (fun _ : ℝ => Real.exp (-eulerMascheroniConstant))
      ~[atTop] (fun _ : ℝ => Real.exp (-eulerMascheroniConstant)) := IsEquivalent.refl
  have hdiv := hconst.div hlog
  change (fun u : ℝ => Real.exp (-eulerMascheroniConstant) /
      Real.log (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ)) ~[atTop]
    (fun u => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log u)) at hdiv
  have hM' : (fun u : ℝ =>
      ((primorial ⌊Real.log u / (4 * Real.log 4)⌋₊).totient : ℝ) /
        (primorial ⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ))
      ~[atTop] (fun u => Real.exp (-eulerMascheroniConstant) /
        Real.log (⌊Real.log u / (4 * Real.log 4)⌋₊ : ℝ)) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using hM
  exact hM'.trans hdiv

/-- Reducing the window ratio from `u` to `u / log u` retains the
double-logarithmic scale. -/
theorem reduced_window_loglog_isEquivalent :
    (fun u : ℝ => Real.log (Real.log (u / Real.log u)))
      ~[atTop] (fun u => Real.log (Real.log u)) := by
  have hlittle : (fun u : ℝ => Real.log (Real.log u)) =o[atTop]
      (fun u => Real.log u) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hbase : (fun u : ℝ => Real.log u - Real.log (Real.log u))
      ~[atTop] (fun u => Real.log u) := IsEquivalent.refl.sub_isLittleO hlittle
  have hlog : (fun u : ℝ => Real.log (u / Real.log u))
      ~[atTop] (fun u => Real.log u) := by
    apply hbase.congr_left
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.log_div (ne_of_gt (by linarith : 0 < u))
      (ne_of_gt (Real.log_pos hu))]
  exact hlog.log Real.tendsto_log_atTop

/-- The reduced window ratio still tends to infinity. -/
theorem reduced_window_ratio_tendsto :
    Tendsto (fun u : ℝ => u / Real.log u) atTop atTop := by
  have hlittle : (fun u : ℝ => Real.log (Real.log u)) =o[atTop]
      (fun u => Real.log u) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hbase : (fun u : ℝ => Real.log u - Real.log (Real.log u))
      ~[atTop] (fun u => Real.log u) := IsEquivalent.refl.sub_isLittleO hlittle
  have hlog : Tendsto (fun u : ℝ => Real.log (u / Real.log u)) atTop atTop := by
    apply hbase.symm.tendsto_atTop Real.tendsto_log_atTop |>.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    rw [Real.log_div (ne_of_gt (by linarith : 0 < u))
      (ne_of_gt (Real.log_pos hu))]
  have hexp := Real.tendsto_exp_atTop.comp hlog
  apply hexp.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  exact Real.exp_log (div_pos (by linarith) (Real.log_pos hu))

/-- The reduced window allows `d / Y → 0` for any radius `D ≤ Y`, while
the corresponding primorial retains the same exact Mertens constant on the
original `D / log X` double-logarithmic scale. -/
theorem reduced_window_primorial_ratio_asymptotic :
    (fun u : ℝ =>
      ((primorial ⌊Real.log (u / Real.log u) / (4 * Real.log 4)⌋₊).totient : ℝ) /
        (primorial ⌊Real.log (u / Real.log u) / (4 * Real.log 4)⌋₊ : ℝ))
      ~[atTop] (fun u => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log u)) := by
  have hM := primorial_cutoff_totient_ratio_asymptotic.comp_tendsto reduced_window_ratio_tendsto
  have hconst : (fun _ : ℝ => Real.exp (-eulerMascheroniConstant))
      ~[atTop] (fun _ : ℝ => Real.exp (-eulerMascheroniConstant)) := IsEquivalent.refl
  have hdiv := hconst.div reduced_window_loglog_isEquivalent
  change (fun u : ℝ => Real.exp (-eulerMascheroniConstant) /
      Real.log (Real.log (u / Real.log u))) ~[atTop]
    (fun u => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log u)) at hdiv
  have hM' : (fun u : ℝ =>
      ((primorial ⌊Real.log (u / Real.log u) / (4 * Real.log 4)⌋₊).totient : ℝ) /
        (primorial ⌊Real.log (u / Real.log u) / (4 * Real.log 4)⌋₊ : ℝ))
      ~[atTop] (fun u => Real.exp (-eulerMascheroniConstant) /
        Real.log (Real.log (u / Real.log u))) := by
    simpa only [Function.comp_def] using hM
  exact hM'.trans hdiv

#print axioms primorial_cutoff_log_isEquivalent
#print axioms primorial_cutoff_totient_ratio_asymptotic
#print axioms reduced_window_loglog_isEquivalent
#print axioms reduced_window_ratio_tendsto
#print axioms reduced_window_primorial_ratio_asymptotic
