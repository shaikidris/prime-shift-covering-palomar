module
public import PrimeShifts.ConditionalLowerBound
public import PrimeNumberTheoremAnd.IEANTN.Mertens
@[expose] public section
open Filter Finset PrimeShifts

/-! The lower-bound proof with the pinned PNT+ Mertens input. -/

/-- The manuscript's lower-bound statement under its prime-supply hypothesis,
with the Mertens input supplied by the pinned PNT+ theorem. -/
theorem lower_bound_with_upstream_mertens
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) →
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
        ∀ᶠ X : ℝ in atTop,
          ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
              ((coveredPrimes X (X ^ θ) H).card : ℝ) →
            C₁ * (Real.log X / Real.log (Real.log (D X / Real.log X))) ≤ (H.card : ℝ) := by
  obtain ⟨C, hM⟩ := prime_reciprocal_input_of_mertens_bound Mertens.sum_prime_div_eq_log_log
  obtain ⟨C₁, hC₁, hbound⟩ := lower_bound_with_mertens_input θ c C (by linarith) hc₀ hP hM
  exact ⟨C₁, hC₁, fun D _ hD => hbound D hD⟩

#print axioms lower_bound_with_upstream_mertens
