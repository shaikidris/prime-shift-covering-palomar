module
public import PrimeShifts.SignedHolderCoverage
@[expose] public section

/-! Choosing an integer moment order for the signed-shift Hölder estimate. -/

namespace PrimeShifts

/-- A moment order above the logarithm bounds the ratio power by e. -/
theorem ratio_rpow_le_exp_one (u : ℝ) (t : ℕ) (hu : 1 ≤ u)
    (ht0 : 0 < t) (ht : Real.log u ≤ t) :
    u ^ ((t : ℝ)⁻¹) ≤ Real.exp 1 := by
  have hu0 : 0 < u := by linarith
  have htR : (0 : ℝ) < t := by exact_mod_cast ht0
  rw [Real.rpow_def_of_pos hu0]
  apply Real.exp_le_exp.mpr
  have h := (div_le_one htR).2 ht
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- The chosen integer moment is at least two and comparable to the logarithm. -/
theorem ceil_log_order_bounds (u : ℝ) (hu : 1 ≤ u) :
    let t := max 2 ⌈Real.log u⌉₊
    2 ≤ t ∧ Real.log u ≤ t ∧ (t : ℝ) ≤ Real.log u + 3 := by
  let t := max 2 ⌈Real.log u⌉₊
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have hceil : Real.log u ≤ (⌈Real.log u⌉₊ : ℝ) := Nat.le_ceil _
  have hceil_up : (⌈Real.log u⌉₊ : ℝ) < Real.log u + 1 := Nat.ceil_lt_add_one hlog
  have ht1 : 2 ≤ t := le_max_left 2 _
  have ht2 : ⌈Real.log u⌉₊ ≤ t := le_max_right 2 _
  refine ⟨ht1, ?_, ?_⟩
  · exact le_trans hceil (by exact_mod_cast ht2)
  ·
    rw [Nat.cast_max]
    apply max_le
    · norm_num
      linarith
    · linarith

/-- Choose the moment order in the conditional signed-shift Hölder estimate. -/
theorem signed_holder_optimized (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (R : ℕ) (hHnonempty : H.Nonempty)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R)
    (hratio : (1 : ℝ) ≤ (2 * (R : ℝ)) / H.card) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) * Real.exp 1 * Real.exp (C+14) *
        Real.log (Real.log ((2 * (R : ℝ)) / H.card) + 4) := by
  let u : ℝ := (2 * (R : ℝ)) / H.card
  let t : ℕ := max 2 ⌈Real.log u⌉₊
  have hchoice := ceil_log_order_bounds u hratio
  have ht2 : 2 ≤ t := hchoice.1
  have htu : Real.log u ≤ t := hchoice.2.1
  have htu' : (t : ℝ) ≤ Real.log u + 3 := hchoice.2.2
  have hroot : u ^ ((t : ℝ)⁻¹) ≤ Real.exp 1 :=
    ratio_rpow_le_exp_one u t hratio (by omega) htu
  have htlog : Real.log (t+1) ≤ Real.log (Real.log u + 4) := by
    apply Real.log_le_log
    · have hh : (0 : ℝ) ≤ t := by positivity
      linarith
    · linarith
  have hlog0 : 0 ≤ Real.log (t+1) := by
    apply Real.log_nonneg
    have hh : (0 : ℝ) ≤ t := by positivity
    linarith
  have hsum := signed_holder_ratio C hM H R t ht2 hHnonempty hH
  have hfactor : 0 ≤ Real.exp (C+14) := (Real.exp_pos _).le
  have hlogprod := mul_le_mul_of_nonneg_left htlog hfactor
  have hcoef : 0 ≤ (H.card : ℝ) := by positivity
  have hB : 0 ≤ Real.exp (C+14) * Real.log (t+1) := mul_nonneg hfactor hlog0
  have h1 := mul_le_mul_of_nonneg_left hroot hcoef
  have h2 := mul_le_mul_of_nonneg_right h1 hB
  have h3 := mul_le_mul_of_nonneg_left hlogprod (show 0 ≤ (H.card : ℝ) * Real.exp 1 by positivity)
  change (∑ h ∈ H, singularFactor h.natAbs) ≤
    (H.card : ℝ) * Real.exp 1 * Real.exp (C+14) * Real.log (Real.log u + 4)
  change (∑ h ∈ H, singularFactor h.natAbs) ≤
    (H.card : ℝ) * u ^ ((t : ℝ)⁻¹) * (Real.exp (C+14) * Real.log (t+1)) at hsum
  nlinarith

/-- A signed list of nonzero shifts of radius R has at most 2R elements. -/
theorem signed_card_le_twice_radius (H : Finset ℤ) (R : ℕ)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) : H.card ≤ 2 * R := by
  let U : Finset ℤ := (Finset.Icc 1 R).biUnion (fun n : ℕ => {(n : ℤ), -(n : ℤ)})
  have hsub : H ⊆ U := by
    intro h hh
    have hh' := hH h hh
    have hn : h.natAbs ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh'.1), hh'.2⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨h.natAbs, hn, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Int.natAbs_eq h
  calc
    H.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 R, ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ Finset.Icc 1 R, 2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact Finset.card_insert_le _ _
    _ = 2 * R := by simp [mul_comm]

/-- The radius-to-cardinality ratio is at least one for a nonempty admissible list. -/
theorem signed_ratio_ge_one (H : Finset ℤ) (R : ℕ) (hHnonempty : H.Nonempty)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) :
    (1 : ℝ) ≤ (2 * (R : ℝ)) / H.card := by
  have hK : (0 : ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr hHnonempty
  apply (le_div_iff₀ hK).2
  have hc := signed_card_le_twice_radius H R hH
  have hreal : (H.card : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hc
  simpa only [one_mul] using hreal

/-- The optimized Hölder estimate for an admissible signed shift list. -/
theorem admissible_holder_optimized (C D : ℝ) (hD : 0 ≤ D)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (H : Finset ℤ) (hHnonempty : H.Nonempty) (hH : AdmissibleShifts D H) :
    (∑ h ∈ H, singularFactor h.natAbs) ≤
      (H.card : ℝ) * Real.exp 1 * Real.exp (C+14) *
        Real.log (Real.log ((2 * (⌊D⌋₊ : ℝ)) / H.card) + 4) := by
  have hh := admissible_natAbs_bound D hD H hH
  exact signed_holder_optimized C hM H ⌊D⌋₊ hHnonempty hh
    (signed_ratio_ge_one H ⌊D⌋₊ hHnonempty hh)

end PrimeShifts
