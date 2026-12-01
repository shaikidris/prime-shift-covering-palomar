module
public import PrimeShifts.CoverCriterion
public import PrimeShifts.PrimorialRatio
public import Mathlib.Tactic
@[expose] public section

/-! Diagonal-error estimates for the sharp moving-window cover. -/

namespace PrimeShifts
open Filter

/-- A square-bounded modulus is negligible on the `d/L` scale. The
statement is uniform in all choices satisfying the eventual inequalities. -/
theorem square_bounded_modulus_eventually_small {α : Type*} {l : Filter α}
    (d L W : α → ℝ) (hdiv : Tendsto (fun x => d x / L x) l atTop)
    (hscale : ∀ᶠ x in l, 0 < L x ∧ 0 ≤ W x ∧ W x ^ 2 * L x ≤ d x)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in l, L x * W x ≤ ε * d x := by
  have hK : 0 < 1 / ε := by positivity
  filter_upwards [hscale, hdiv.eventually (eventually_ge_atTop ((1 / ε) ^ 2))] with x hs hl
  have hk : (1 / ε) ^ 2 * L x ≤ d x := (le_div_iff₀ hs.1).mp hl
  have hm := mixed_ratio_of_square_bounds (d x) (L x) (W x) (1 / ε)
    (le_of_lt hs.1) hs.2.2 hk
  have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt hε)
  have heq : ε * ((1 / ε) * L x * W x) = L x * W x := by field_simp
  rw [heq] at hmul
  exact hmul

/-- Prime supply, a threshold fraction, and a small modulus-to-window ratio
imply the explicit diagonal hypothesis in the finite sharp cover. -/
theorem sharp_diagonal_from_supply (C Y W N L T d A lam ρ ε : ℝ)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hgeom : C ≤ A * Y * W) (hsupply : lam * Y ≤ N * L)
    (hthreshold : ρ * N ≤ T) (hsmall : A * L * W ≤ ε * lam * ρ * d) :
    C ≤ ε * d * T := by
  have h1 := mul_le_mul_of_nonneg_left hgeom hlam.le
  have h2 := mul_le_mul_of_nonneg_right hsupply (mul_nonneg hA hW)
  have h3 := mul_le_mul_of_nonneg_right hsmall hN
  have h4 := mul_le_mul_of_nonneg_left hthreshold (show 0 ≤ ε * lam * d by positivity)
  have hfinal : lam * C ≤ lam * (ε * d * T) := by nlinarith
  exact le_of_mul_le_mul_left hfinal hlam

/-- For every fixed positive error, the finite diagonal hypothesis eventually
follows from prime supply, threshold supply, geometry, and the primorial
square bound. -/
theorem sharp_diagonal_eventually {α : Type*} {l : Filter α}
    (C Y W N L T d : α → ℝ) (A lam ρ ε : ℝ)
    (hA : 0 < A) (hlam : 0 < lam) (hρ : 0 < ρ) (hε : 0 < ε)
    (hdiv : Tendsto (fun x => d x / L x) l atTop)
    (hsquare : ∀ᶠ x in l, 0 < L x ∧ 0 ≤ W x ∧ W x ^ 2 * L x ≤ d x)
    (hinputs : ∀ᶠ x in l, 0 ≤ N x ∧ 0 ≤ d x ∧
      C x ≤ A * Y x * W x ∧ lam * Y x ≤ N x * L x ∧ ρ * N x ≤ T x) :
    ∀ᶠ x in l, C x ≤ ε * d x * T x := by
  let δ := ε * lam * ρ / A
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmod := square_bounded_modulus_eventually_small d L W hdiv hsquare δ hδ
  filter_upwards [hsquare, hinputs, hmod] with x hs hi hm
  have hscaled := mul_le_mul_of_nonneg_left hm (le_of_lt hA)
  have heq : A * (δ * d x) = ε * lam * ρ * d x := by dsimp [δ]; field_simp
  rw [heq] at hscaled
  have hsmall : A * L x * W x ≤ ε * lam * ρ * d x := by nlinarith
  exact sharp_diagonal_from_supply (C x) (Y x) (W x) (N x) (L x) (T x) (d x)
    A lam ρ ε hs.2.1 hi.1 hi.2.1 hA.le hlam hε.le hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hsmall

/-- The conservative primorial associated with a window-to-log ratio. -/
noncomputable def sharpWindowPrimorial (d L : ℝ) : ℕ :=
  primorial ⌊Real.log (d / L) / (4 * Real.log 4)⌋₊

/-- The chosen primorial meets the square bound required by the diagonal
argument whenever the window-to-log ratio diverges. -/
theorem sharp_window_primorial_square_eventually {α : Type*} {l : Filter α}
    (d L : α → ℝ) (hdiv : Tendsto (fun x => d x / L x) l atTop)
    (hL : ∀ᶠ x in l, 0 < L x) :
    ∀ᶠ x in l, 0 < L x ∧ 0 ≤ (sharpWindowPrimorial (d x) (L x) : ℝ) ∧
      (sharpWindowPrimorial (d x) (L x) : ℝ) ^ 2 * L x ≤ d x := by
  filter_upwards [hL, hdiv.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hu
  have hs := primorial_log_cutoff_sq_le (d x / L x) hu
  change (sharpWindowPrimorial (d x) (L x) : ℝ) ^ 2 ≤ d x / L x at hs
  exact ⟨hx, by positivity, (le_div_iff₀ hx).mp hs⟩

/-- The diagonal condition follows for the chosen primorial from explicit
geometry, prime supply, and threshold supply. -/
theorem sharp_primorial_diagonal_eventually {α : Type*} {l : Filter α}
    (C Y N L T d : α → ℝ) (A lam ρ ε : ℝ)
    (hA : 0 < A) (hlam : 0 < lam) (hρ : 0 < ρ) (hε : 0 < ε)
    (hdiv : Tendsto (fun x => d x / L x) l atTop)
    (hL : ∀ᶠ x in l, 0 < L x)
    (hinputs : ∀ᶠ x in l, 0 ≤ N x ∧ 0 ≤ d x ∧
      C x ≤ A * Y x * (sharpWindowPrimorial (d x) (L x) : ℝ) ∧
      lam * Y x ≤ N x * L x ∧ ρ * N x ≤ T x) :
    ∀ᶠ x in l, C x ≤ ε * d x * T x := by
  exact sharp_diagonal_eventually C Y (fun x => sharpWindowPrimorial (d x) (L x))
    N L T d A lam ρ ε hA hlam hρ hε hdiv
    (sharp_window_primorial_square_eventually d L hdiv hL) hinputs

end PrimeShifts
