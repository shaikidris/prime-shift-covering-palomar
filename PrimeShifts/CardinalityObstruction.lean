module
public import PrimeShifts.MomentOrder
@[expose] public section

/-! The explicit cardinality obstruction before the final asymptotic inversion. -/

namespace PrimeShifts
open Filter Finset

/-- Coverage and prime supply imply the ratio-form cardinality inequality. -/
theorem conditional_cardinality_obstruction (θ c C : ℝ) (hθ : 0 < θ) (hc : 0 < c)
    (hP : ShortIntervalPrimeSupply θ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 0 ≤ D →
      ∀ H : Finset ℤ, H.Nonempty → AdmissibleShifts D H →
      c * ((primesInBlock X (X^θ)).card : ℝ) ≤ ((coveredPrimes X (X^θ) H).card : ℝ) →
      c*c₀*Real.log X ≤ (16392 / θ^2) *
        ((H.card : ℝ) * Real.exp 1 * Real.exp (C+14) *
          Real.log (Real.log ((2 * (⌊D⌋₊ : ℝ)) / H.card) + 4)) := by
  obtain ⟨c₀, hc₀, hforce⟩ := coverage_forces_singular_sum θ c hθ hc hP
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hforce] with X hX
  intro D hD H hne hH hcover
  have hnz : ∀ h ∈ H, h ≠ 0 := fun h hh => (hH h hh).1
  have hleft := hX H hnz hcover
  have hright := admissible_holder_optimized C D hD hM H hne hH
  have hcoef : (0 : ℝ) ≤ 16392 / θ^2 := by positivity
  exact hleft.trans (mul_le_mul_of_nonneg_left hright hcoef)

end PrimeShifts
