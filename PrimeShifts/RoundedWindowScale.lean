module
public import PrimeShifts.ReducedWindowScale
@[expose] public section

/-! The rounded reduced window remains small compared with the block. -/

namespace PrimeShifts
open Filter
open scoped Topology

theorem rounded_reduced_window_block_fraction_tendsto {α : Type*} {l : Filter α}
    (D Y u : α → ℝ) (hu : Tendsto u l atTop)
    (hscale : ∀ᶠ x in l, 0 ≤ D x ∧ 0 < Y x ∧ D x ≤ Y x) :
    Tendsto (fun x => (⌊D x / Real.log (u x)⌋₊ : ℝ) / Y x) l (𝓝 0) := by
  have hreal := reduced_window_block_fraction_tendsto D Y u hu hscale
  have hlog : Tendsto (fun x => Real.log (u x)) l atTop := Real.tendsto_log_atTop.comp hu
  apply squeeze_zero' ?_ ?_ hreal
  · filter_upwards [hscale] with x hs
    exact div_nonneg (by positivity) (le_of_lt hs.2.1)
  · filter_upwards [hscale, hlog.eventually (eventually_gt_atTop (0 : ℝ))] with x hs hl
    exact div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg hs.1 (le_of_lt hl)))
      (le_of_lt hs.2.1)

/-- The same bound for the exact integer window used in the primorial
rounding theorem, with original radius `D = L*u`. -/
theorem rounded_reduced_window_from_ratio_tendsto {α : Type*} {l : Filter α}
    (L Y u : α → ℝ) (hu : Tendsto u l atTop)
    (hscale : ∀ᶠ x in l, 0 ≤ L x * u x ∧ 0 < Y x ∧ L x * u x ≤ Y x) :
    Tendsto (fun x => (⌊L x * (u x / Real.log (u x))⌋₊ : ℝ) / Y x) l (𝓝 0) := by
  have h := rounded_reduced_window_block_fraction_tendsto (fun x => L x * u x) Y u hu hscale
  apply h.congr'
  filter_upwards [] with x
  congr 2
  simp only [div_eq_mul_inv, mul_assoc]

end PrimeShifts
