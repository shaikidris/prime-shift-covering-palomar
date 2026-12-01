module
public import PrimeShifts.PrimePairAsymptotic
@[expose] public section

/-! Uniform signed-shift prime-pair bounds for real-endpoint blocks. -/

namespace PrimeShifts
open Filter

/-- Number of integer positions in a real-endpoint block. -/
noncomputable def naturalBlockLength (X Y : ℝ) : ℕ := ⌊X+Y⌋₊ - ⌊X⌋₊

/-- The number of integer positions differs from the real length by less than one. -/
theorem naturalBlockLength_bounds (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Y - 1 < (naturalBlockLength X Y : ℝ) ∧ (naturalBlockLength X Y : ℝ) < Y + 1 := by
  have hmono : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith)
  have h1 := Nat.floor_le hX
  have h2 := Nat.floor_le (show 0 ≤ X+Y by linarith)
  have h3 := Nat.lt_floor_add_one X
  have h4 := Nat.lt_floor_add_one (X+Y)
  unfold naturalBlockLength
  rw [Nat.cast_sub hmono]
  constructor <;> linarith

/-- Uniform even-shift bounds in terms of the natural block length. -/
theorem real_blocks_natural_scale : ∃ T : ℝ, ∀ X Y : ℝ, 0 ≤ X → T ≤ Y →
    ∀ k : ℕ, Even k → k ≠ 0 →
      ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
        2049 * singularFactor k * naturalBlockLength X Y / (Real.log (naturalBlockLength X Y : ℝ))^2 ∧
      ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
        2049 * singularFactor k * naturalBlockLength X Y / (Real.log (naturalBlockLength X Y : ℝ))^2 := by
  obtain ⟨Np, hp⟩ := Filter.eventually_atTop.mp prime_pair_eventual_uniform
  obtain ⟨Nn, hn⟩ := Filter.eventually_atTop.mp prime_pair_negative_eventual_uniform
  let N := max Np Nn
  refine ⟨(N : ℝ) + 2, ?_⟩
  intro X Y hX hY k hk hk0
  have hy0 : 0 ≤ Y := by
    have hh : (0 : ℝ) ≤ N := by positivity
    linarith
  have hb := naturalBlockLength_bounds X Y hX hy0
  have hLN : N ≤ naturalBlockLength X Y := by
    have hr : (N : ℝ) ≤ naturalBlockLength X Y := by linarith
    exact_mod_cast hr
  have hmono : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith)
  have hB : ⌊X+Y⌋₊ + 1 = (⌊X⌋₊ + 1) + naturalBlockLength X Y := by
    unfold naturalBlockLength
    omega
  constructor
  · rw [covered_positive_eq, hB]
    exact hp _ (le_trans (Nat.le_max_left _ _) hLN) _ k hk hk0
  · rw [covered_negative_eq, hB]
    exact hn _ (le_trans (Nat.le_max_right _ _) hLN) _ k hk hk0

/-- Compare natural and real logarithmic block scales. -/
theorem naturalBlockLength_scale (X Y : ℝ) (hX : 0 ≤ X) (hY : 4 ≤ Y) :
    (naturalBlockLength X Y : ℝ) / (Real.log (naturalBlockLength X Y : ℝ))^2 ≤
      8 * Y / (Real.log Y)^2 := by
  let L : ℝ := naturalBlockLength X Y
  have hb := naturalBlockLength_bounds X Y hX (by linarith)
  change Y - 1 < L ∧ L < Y + 1 at hb
  have hL : 2 ≤ L := by linarith [hb.1]
  have hupper : L ≤ 2 * Y := by linarith [hb.2]
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hYsq : Y ≤ L^2 := by nlinarith [sq_nonneg (L-2)]
  have hlog : Real.log Y ≤ 2 * Real.log L := by
    have hh := Real.log_le_log (show 0 < Y by linarith) hYsq
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hsq : (Real.log Y)^2 ≤ 4 * (Real.log L)^2 := by nlinarith
  apply (div_le_div_iff₀ (sq_pos_of_pos hlogL) (sq_pos_of_pos hlogY)).2
  have hm := mul_le_mul hupper hsq (sq_nonneg (Real.log Y)) (by positivity : (0:ℝ) ≤ 2*Y)
  nlinarith

/-- Uniform even-shift bounds for real-endpoint blocks. -/
theorem real_blocks_even_uniform : ∃ T : ℝ, ∀ X Y : ℝ, 0 ≤ X → T ≤ Y →
    ∀ k : ℕ, Even k → k ≠ 0 →
      ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
        16392 * singularFactor k * Y / (Real.log Y)^2 ∧
      ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
        16392 * singularFactor k * Y / (Real.log Y)^2 := by
  obtain ⟨T, hT⟩ := real_blocks_natural_scale
  refine ⟨max T 4, ?_⟩
  intro X Y hX hY k hk hk0
  have hy4 : 4 ≤ Y := le_trans (le_max_right T 4) hY
  have hb := hT X Y hX (le_trans (le_max_left T 4) hY) k hk hk0
  have hs := naturalBlockLength_scale X Y hX hy4
  have hF := singularFactor_pos k
  have hm := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2049 * singularFactor k by positivity)
  have heq : 2049 * singularFactor k * (naturalBlockLength X Y : ℝ) /
      (Real.log (naturalBlockLength X Y : ℝ))^2 ≤
      16392 * singularFactor k * Y / (Real.log Y)^2 := by
    convert hm using 1 <;> ring
  exact ⟨hb.1.trans heq, hb.2.trans heq⟩

/-- Odd signed shifts have at most one pair. -/
theorem odd_block_at_most_one (X Y : ℝ) (k : ℕ) (hk : Odd k) :
    (coveredBySingleShift X Y (k : ℤ)).card ≤ 1 ∧
      (coveredBySingleShift X Y (-(k : ℤ))).card ≤ 1 := by
  constructor
  · rw [covered_positive_eq]
    exact odd_shift_prime_count_le_one _ _ k hk
  · rw [covered_negative_eq]
    exact negative_odd_shift_bound _ _ k hk

/-- Uniform real-block bounds for positive and negative natural shifts. -/
theorem real_blocks_all_natural_shifts : ∃ T : ℝ, ∀ X Y : ℝ, 0 ≤ X → T ≤ Y →
    ∀ k : ℕ, k ≠ 0 →
      ((coveredBySingleShift X Y (k : ℤ)).card : ℝ) ≤
        16392 * singularFactor k * Y / (Real.log Y)^2 ∧
      ((coveredBySingleShift X Y (-(k : ℤ))).card : ℝ) ≤
        16392 * singularFactor k * Y / (Real.log Y)^2 := by
  obtain ⟨T, hT⟩ := real_blocks_even_uniform
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp sqrt_log_error_eventually
  refine ⟨max (max T U) 4, ?_⟩
  intro X Y hX hY k hk0
  have hTY : T ≤ Y := le_trans (le_trans (le_max_left T U) (le_max_left (max T U) 4)) hY
  have hUY : U ≤ Y := le_trans (le_trans (le_max_right T U) (le_max_left (max T U) 4)) hY
  have h4 : 4 ≤ Y := le_trans (le_max_right (max T U) 4) hY
  rcases Nat.even_or_odd k with heven | hodd
  · exact hT X Y hX hTY k heven hk0
  · have hc := odd_block_at_most_one X Y k hodd
    have hsqrt : (1 : ℝ) ≤ Real.sqrt Y := by
      apply (Real.le_sqrt (by norm_num) (by linarith)).2
      nlinarith
    have hscale : (1 : ℝ) ≤ Y / (Real.log Y)^2 := by
      have hh := hU Y hUY
      nlinarith
    have hF := one_le_singularFactor k
    have hnon : 0 ≤ Y / (Real.log Y)^2 := by positivity
    have hm := mul_le_mul hF hscale (by positivity : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ singularFactor k)
    have htarget : (1 : ℝ) ≤ 16392 * singularFactor k * Y / (Real.log Y)^2 := by
      have hs : 0 ≤ singularFactor k * (Y / (Real.log Y)^2) := by positivity
      simp only [div_eq_mul_inv] at hm hs ⊢
      nlinarith
    constructor
    · apply le_trans _ htarget
      exact_mod_cast hc.1
    · apply le_trans _ htarget
      exact_mod_cast hc.2

/-- Uniform real-block bounds for all nonzero integer shifts. -/
theorem real_blocks_all_integer_shifts : ∃ T : ℝ, ∀ X Y : ℝ, 0 ≤ X → T ≤ Y →
    ∀ h : ℤ, h ≠ 0 →
      ((coveredBySingleShift X Y h).card : ℝ) ≤
        16392 * singularFactor h.natAbs * Y / (Real.log Y)^2 := by
  obtain ⟨T, hT⟩ := real_blocks_all_natural_shifts
  refine ⟨T, ?_⟩
  intro X Y hX hY h hh
  have hk : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have ht := hT X Y hX hY h.natAbs hk
  rcases Int.natAbs_eq h with hp | hn
  · rw [hp]
    exact ht.1
  · calc
      ((coveredBySingleShift X Y h).card : ℝ) =
          ((coveredBySingleShift X Y (-(h.natAbs : ℤ))).card : ℝ) :=
            congrArg (fun j : ℤ => ((coveredBySingleShift X Y j).card : ℝ)) hn
      _ ≤ _ := ht.2

/-- The manuscript-scale bound for every fixed positive block exponent. -/
theorem real_power_blocks_pair_bound (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ h : ℤ, h ≠ 0 →
      ((coveredBySingleShift X (X^θ) h).card : ℝ) ≤
        (16392 / θ^2) * singularFactor h.natAbs * (X^θ) / (Real.log X)^2 := by
  obtain ⟨T, hT⟩ := real_blocks_all_integer_shifts
  have hY := (tendsto_rpow_atTop hθ).eventually_ge_atTop T
  filter_upwards [hY, Filter.eventually_ge_atTop (1 : ℝ)] with X hXpow hX
  intro h hh
  have hXpos : 0 < X := by linarith
  have hb := hT X (X^θ) (by linarith) hXpow h hh
  rw [Real.log_rpow hXpos] at hb
  have heq : 16392 * singularFactor h.natAbs * X^θ / (θ * Real.log X)^2 =
      (16392 / θ^2) * singularFactor h.natAbs * X^θ / (Real.log X)^2 := by
    field_simp
  rw [heq] at hb
  exact hb

end PrimeShifts
