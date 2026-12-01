module
public import PrimeShifts.AsymptoticInversion
@[expose] public section

/-! The paper-scale lower bound, with the Mertens input explicit. -/

namespace PrimeShifts
open Filter Finset

theorem lower_bound_with_mertens_input
    (θ c C : ℝ) (hθ : 0 < θ) (hc : 0 < c)
    (hP : ShortIntervalPrimeSupply θ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ D : ℝ → ℝ,
      Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
      ∀ᶠ X : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D X) H →
        c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
          ((coveredPrimes X (X ^ θ) H).card : ℝ) →
        C₁ * (Real.log X / Real.log (Real.log (D X / Real.log X))) ≤ (H.card : ℝ) := by
  obtain ⟨c₀, hc₀, hobs⟩ := conditional_cardinality_obstruction θ c C hθ hc hP hM
  obtain ⟨c₁, hc₁, hforce⟩ := coverage_forces_singular_sum θ c hθ hc hP
  let a : ℝ := c*c₀
  let b : ℝ := (16392 / θ^2) * Real.exp 1 * Real.exp (C+14)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨C₁, hC₁, hinv⟩ := invert_cardinality_paper_scale a b ha hb
  refine ⟨C₁, hC₁, ?_⟩
  intro D hD
  have hdlog := Real.tendsto_log_atTop.comp hD
  have hdloglog := Real.tendsto_log_atTop.comp hdlog
  filter_upwards [hobs, hforce, Filter.eventually_ge_atTop (2 : ℝ),
    hD.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hdlog.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hdloglog.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with
    X hXobs hXforce hX hratio hlog hloglog
  intro H hH hcover
  have hXlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hDL : Real.log X ≤ D X := (one_le_div hXlog).1 hratio
  have hD0 : 0 ≤ D X := by linarith
  have hne : H.Nonempty := by
    by_contra hh
    have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    have hf := hXforce H (fun h hh => (hH h hh).1) hcover
    rw [hempty] at hf
    simp only [sum_empty] at hf
    have : 0 < c*c₁*Real.log X := by positivity
    linarith
  have hk : (0 : ℝ) < H.card := by exact_mod_cast hne.card_pos
  have hraw := hXobs (D X) hD0 H hne hH hcover
  have hfloor : (⌊D X⌋₊ : ℝ) ≤ D X := Nat.floor_le hD0
  have hsmall : 1 ≤ (2 * (⌊D X⌋₊ : ℝ)) / H.card :=
    signed_ratio_ge_one H ⌊D X⌋₊ hne (admissible_natAbs_bound (D X) hD0 H hH)
  have hbig : (2 * (⌊D X⌋₊ : ℝ)) / H.card ≤ (2 * D X) / H.card := by
    apply div_le_div_of_nonneg_right _ hk.le
    linarith
  have hlogs : Real.log (Real.log ((2 * (⌊D X⌋₊ : ℝ)) / H.card) + 4) ≤
      Real.log (Real.log ((2 * D X) / H.card) + 4) := by
    have hi := Real.log_le_log (show 0 < (2 * (⌊D X⌋₊ : ℝ)) / H.card by linarith) hbig
    apply Real.log_le_log
    · have := Real.log_nonneg hsmall
      linarith
    · linarith
  have hstrength : a * Real.log X ≤ b * ((H.card : ℝ) *
      Real.log (Real.log ((2 * D X) / H.card) + 4)) := by
    have hs := mul_le_mul_of_nonneg_left hlogs (show 0 ≤ (H.card : ℝ) by positivity)
    have hs' := mul_le_mul_of_nonneg_left hs (le_of_lt hb)
    dsimp [a, b] at *
    nlinarith
  exact hinv (D X) (Real.log X) H.card hXlog hDL hk hlog hloglog hstrength

end PrimeShifts
