module
public import PNTLowerBound
public import PNTUpperBound
public import PNTDyadic
@[expose] public section

/-!
# Assembly of Theorem 1 (short-interval and unconditional dyadic forms)

Combines the Selberg/moment lower bound and primorial greedy in-block upper bound into the two
selected declarations, and specializes `θ = 1` unconditionally on `(X, 2X]`.
This assembly uses the pinned PNT+ prime-number and Mertens theorems.
-/

namespace PrimeShifts

/-- Complete assembly of Theorem 1 on `(X, X + X^θ]` from `ShortIntervalPrimeSupply θ`. -/
theorem minShiftCover_shortInterval_order_stable
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧
          0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X (X ^ θ) H).card : ℝ) →
            C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  obtain ⟨C₁, hC₁, hLower⟩ := lower_bound_with_upstream_mertens θ c hθ₁ hθ₂ hc₀ hc₁ hP
  obtain ⟨C₂, _hC₂, hUpper⟩ := upper_bound_with_upstream_mertens θ c hθ₁ hθ₂ hc₀ hc₁ hP
  refine ⟨C₁, max C₁ C₂, hC₁, le_max_left C₁ C₂, ?_⟩
  intro D hD hTend
  filter_upwards [hLower D hD hTend, hUpper D hD hTend] with X hL hU
  rcases hU with ⟨hPpos, hLogPos, hScalePos, H, hAdm, hCov, hCard⟩
  refine ⟨hPpos, hLogPos, hScalePos, hL, H, hAdm, hCov, ?_⟩
  exact hCard.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hScalePos.le)

/-- Complete unconditional assembly of Theorem 1 on `(X, 2X]`. -/
theorem minShiftCover_dyadic_order_stable
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X X
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧
          0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X X H).card : ℝ) →
            C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X X H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  have h12 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hMain⟩ :=
    minShiftCover_shortInterval_order_stable 1 c h12 le_rfl hc₀ hc₁ dyadicSupply_from_upstreamPNT
  refine ⟨C₁, C₂, hC₁, hC₁₂, ?_⟩
  intro D hD hTend
  have hD1 : ∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ (1 : ℝ) := by
    filter_upwards [hD, Filter.eventually_ge_atTop (0 : ℝ)] with X hDX _hX0
    simpa [Real.rpow_one] using hDX
  filter_upwards [hMain D hD1 hTend, Filter.eventually_ge_atTop (0 : ℝ)] with X hX _hX0
  simpa [Real.rpow_one] using hX

end PrimeShifts

#print axioms PrimeShifts.minShiftCover_shortInterval_order_stable
#print axioms PrimeShifts.minShiftCover_dyadic_order_stable
