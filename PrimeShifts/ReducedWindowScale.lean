module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

/-! A slowly reduced window for the sharp moving-window construction. -/

namespace PrimeShifts
open Filter
open scoped Topology

/-- If the original radius is at most the block length, dividing it by
`log u` makes the new window negligible relative to the block whenever
`u → ∞`. This holds for arbitrary radius and block functions. -/
theorem reduced_window_block_fraction_tendsto {α : Type*} {l : Filter α}
    (D Y u : α → ℝ) (hu : Tendsto u l atTop)
    (hscale : ∀ᶠ x in l, 0 ≤ D x ∧ 0 < Y x ∧ D x ≤ Y x) :
    Tendsto (fun x => (D x / Real.log (u x)) / Y x) l (𝓝 0) := by
  have hlog : Tendsto (fun x => Real.log (u x)) l atTop := Real.tendsto_log_atTop.comp hu
  have hinv : Tendsto (fun x => (Real.log (u x))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  apply squeeze_zero' ?_ ?_ hinv
  · filter_upwards [hscale, hlog.eventually (eventually_gt_atTop (0 : ℝ))] with x hs hl
    exact div_nonneg (div_nonneg hs.1 (le_of_lt hl)) (le_of_lt hs.2.1)
  · filter_upwards [hscale, hlog.eventually (eventually_gt_atTop (0 : ℝ))] with x hs hl
    have hratio : D x / Y x ≤ 1 := (div_le_one hs.2.1).2 hs.2.2
    have hinvpos : 0 ≤ (Real.log (u x))⁻¹ := inv_nonneg.mpr (le_of_lt hl)
    have hmul := mul_le_mul_of_nonneg_right hratio hinvpos
    have heq : (D x / Real.log (u x)) / Y x = D x / Y x * (Real.log (u x))⁻¹ := by ring
    rw [heq]
    simpa using hmul

end PrimeShifts
