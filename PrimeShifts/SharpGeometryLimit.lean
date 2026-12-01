module
public import PrimeShifts.SharpBlockDiagonal
public import PrimeShifts.RoundedWindowScale
@[expose] public section

/-! Sharp asymptotics for the integer moving-window support. -/

namespace PrimeShifts
open Filter Finset
open scoped Topology

/-- Integer endpoint rounding changes the common window-support length by
less than two positions. -/
theorem sharp_window_support_two_sided (X Y : ℝ) (d : ℕ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Y + d ≤ ((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) ∧
    ((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) ≤ Y + d + 2 := by
  have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
  have hab : sharpBlockStart X ≤ sharpBlockEnd X Y := by
    dsimp [sharpBlockStart, sharpBlockEnd]
    exact_mod_cast (show ⌊X⌋₊ ≤ ⌊X + Y⌋₊ + 1 by omega)
  have hcard := moving_window_support_card (sharpBlockStart X) (sharpBlockEnd X Y) d hab
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcard
  dsimp [sharpBlockStart, sharpBlockEnd] at hreal ⊢
  push_cast at hreal
  have hxlo := Nat.floor_le hX
  have hxhi := Nat.lt_floor_add_one X
  have hylo := Nat.floor_le (show 0 ≤ X + Y by linarith)
  have hyhi := Nat.lt_floor_add_one (X + Y)
  constructor <;> linarith

/-- If `d/Y → 0`, the common integer window support is asymptotic to the
real block length, retaining the leading constant one. -/
theorem sharp_window_support_ratio_tendsto {α : Type*} {l : Filter α}
    (X Y : α → ℝ) (d : α → ℕ)
    (hY : Tendsto Y l atTop)
    (hdY : Tendsto (fun x => (d x : ℝ) / Y x) l (𝓝 0))
    (hX : ∀ᶠ x in l, 0 ≤ X x) :
    Tendsto (fun x =>
      ((Ico (sharpBlockStart (X x)) (sharpBlockEnd (X x) (Y x) + (d x : ℤ))).card : ℝ) /
        Y x) l (𝓝 1) := by
  have hinv : Tendsto (fun x => (2 : ℝ) / Y x) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hY).const_mul (2 : ℝ)
  have hupper := hdY.add hinv
  simp only [add_zero] at hupper
  have hdiff : Tendsto (fun x =>
      ((Ico (sharpBlockStart (X x)) (sharpBlockEnd (X x) (Y x) + (d x : ℤ))).card : ℝ) /
        Y x - 1) l (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hX, hY.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hy
      have hb := sharp_window_support_two_sided (X x) (Y x) (d x) hx hy.le
      have hS : Y x ≤ ((Ico (sharpBlockStart (X x))
          (sharpBlockEnd (X x) (Y x) + (d x : ℤ))).card : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ d x by positivity]
      exact sub_nonneg.mpr ((one_le_div hy).2 hS)
    · filter_upwards [hX, hY.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hy
      have hb := sharp_window_support_two_sided (X x) (Y x) (d x) hx hy.le
      have hh := div_le_div_of_nonneg_right hb.2 hy.le
      rw [add_div, add_div, div_self (ne_of_gt hy)] at hh
      linarith
  have h := hdiff.add_const 1
  simpa using h

end PrimeShifts
