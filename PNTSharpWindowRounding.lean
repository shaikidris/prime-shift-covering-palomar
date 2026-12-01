module
public import PNTSharpPrimorial
public import PrimeShifts.ReducedWindowScale
@[expose] public section

open Filter Asymptotics Real Nat PrimeShifts

/-! Integer rounding of the reduced moving window and its primorial scale. -/

/-- Flooring `L * (u/log u)` does not change its ratio to `L`. -/
theorem rounded_reduced_window_ratio_isEquivalent {α : Type*} {l : Filter α}
    (L u : α → ℝ) (hL : Tendsto L l atTop) (hu : Tendsto u l atTop) :
    (fun x => (⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x)
      ~[l] (fun x => u x / Real.log (u x)) := by
  have hred : Tendsto (fun x => u x / Real.log (u x)) l atTop :=
    reduced_window_ratio_tendsto.comp hu
  have hwindow : Tendsto (fun x => L x * (u x / Real.log (u x))) l atTop :=
    hL.atTop_mul_atTop₀ hred
  have hfloor := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).comp_tendsto hwindow
  have href : L ~[l] L := IsEquivalent.refl
  have hquot := hfloor.div href
  change (fun x => (⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x)
      ~[l] (fun x => (L x * (u x / Real.log (u x))) / L x) at hquot
  apply hquot.congr_right
  filter_upwards [hL.eventually (eventually_ne_atTop 0)] with x hx
  field_simp

/-- The integer window divided by `L` still tends to infinity. -/
theorem rounded_reduced_window_ratio_tendsto {α : Type*} {l : Filter α}
    (L u : α → ℝ) (hL : Tendsto L l atTop) (hu : Tendsto u l atTop) :
    Tendsto (fun x => (⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x) l atTop := by
  exact (rounded_reduced_window_ratio_isEquivalent L u hL hu).symm.tendsto_atTop
    (reduced_window_ratio_tendsto.comp hu)

/-- The logarithm of the integer-window ratio has the same double-logarithm
as the original radius ratio. -/
theorem rounded_reduced_window_loglog_isEquivalent {α : Type*} {l : Filter α}
    (L u : α → ℝ) (hL : Tendsto L l atTop) (hu : Tendsto u l atTop) :
    (fun x => Real.log (Real.log ((⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x)))
      ~[l] (fun x => Real.log (Real.log (u x))) := by
  have hred : Tendsto (fun x => u x / Real.log (u x)) l atTop :=
    reduced_window_ratio_tendsto.comp hu
  have hfirst := (rounded_reduced_window_ratio_isEquivalent L u hL hu).log hred
  have hlogred : Tendsto (fun x => Real.log (u x / Real.log (u x))) l atTop :=
    Real.tendsto_log_atTop.comp hred
  have hsecond := hfirst.log hlogred
  have hlast := reduced_window_loglog_isEquivalent.comp_tendsto hu
  exact hsecond.trans (by simpa only [Function.comp_def] using hlast)

/-- The primorial chosen from the integer window has the exact Mertens
constant on the original radius scale. -/
theorem rounded_reduced_window_primorial_ratio {α : Type*} {l : Filter α}
    (L u : α → ℝ) (hL : Tendsto L l atTop) (hu : Tendsto u l atTop) :
    (fun x =>
      ((primorial ⌊Real.log ((⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x) /
        (4 * Real.log 4)⌋₊).totient : ℝ) /
      (primorial ⌊Real.log ((⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x) /
        (4 * Real.log 4)⌋₊ : ℝ)) ~[l]
      (fun x => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log (u x))) := by
  have hM := primorial_cutoff_totient_ratio_asymptotic.comp_tendsto
    (rounded_reduced_window_ratio_tendsto L u hL hu)
  have hlog := rounded_reduced_window_loglog_isEquivalent L u hL hu
  have hconst : (fun _ : α => Real.exp (-eulerMascheroniConstant))
      ~[l] (fun _ : α => Real.exp (-eulerMascheroniConstant)) := IsEquivalent.refl
  have hdiv := hconst.div hlog
  change (fun x => Real.exp (-eulerMascheroniConstant) /
      Real.log (Real.log ((⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / L x))) ~[l]
    (fun x => Real.exp (-eulerMascheroniConstant) / Real.log (Real.log (u x))) at hdiv
  exact (by simpa only [Function.comp_def] using hM.trans hdiv)

#print axioms rounded_reduced_window_ratio_isEquivalent
#print axioms rounded_reduced_window_ratio_tendsto
#print axioms rounded_reduced_window_loglog_isEquivalent
#print axioms rounded_reduced_window_primorial_ratio
