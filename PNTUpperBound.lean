module
public import PrimeShifts.UpperBoundConditional
public import PNTBlockModulus
@[expose] public section
open Filter PrimeShifts

/-! The upper-bound proof with the pinned PNT+ third Mertens input. -/

theorem upper_bound_with_upstream_mertens
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) →
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
        ∀ᶠ X : ℝ in atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧ 0 < scale ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  exact upper_bound_with_chosen_totient θ c (by linarith) hθ₂ hc₁ hP chosen_primorial_ratio_bound

#print axioms upper_bound_with_upstream_mertens
