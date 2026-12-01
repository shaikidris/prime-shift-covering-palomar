module
public import PrimeShifts.FiberPairCount
public import PrimeShifts.SharpGreedy
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
@[expose] public section

/-! Exact discrete window overlap and weighted shift selection. -/

namespace PrimeShifts
open Finset

/-- Two length-`d` integer windows whose starting points are distance `h`
apart overlap in exactly `d-h` integer positions, up to the window cutoff. -/
theorem integer_windows_overlap (p h d : ℤ) (hh : 0 ≤ h) :
    (((Ico p (p + d) ∩ Ico (p + h) (p + h + d)).card : ℤ)) = max 0 (d - h) := by
  rw [Ico_inter_Ico]
  have hp : max p (p + h) = p + h := max_eq_right (by omega)
  have hq : min (p + d) (p + h + d) = p + d := min_eq_left (by omega)
  rw [hp, hq]
  by_cases hle : h ≤ d
  · rw [Int.card_Ico_of_le (a := p + h) (b := p + d) (by omega)]
    rw [max_eq_right (by omega)]
    omega
  · have he : Ico (p + h) (p + d) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [he]
    simp [max_eq_left (show d - h ≤ 0 by omega)]

/-- An upper bound for total nonnegative weight turns a weighted mean of
shift gains into one shift attaining at least that mean. -/
theorem exists_weighted_gain {α : Type*} [DecidableEq α] (J : Finset α)
    (weight gain : α → ℝ) (total lower : ℝ) (hne : J.Nonempty)
    (hw : ∀ j ∈ J, 0 ≤ weight j)
    (hsum : ∑ j ∈ J, weight j ≤ total)
    (hlower : lower ≤ ∑ j ∈ J, weight j * gain j)
    (hgain : ∀ j ∈ J, 0 ≤ gain j) :
    ∃ j ∈ J, lower ≤ total * gain j := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image J gain hne
  refine ⟨j, hj, hlower.trans ?_⟩
  calc
    ∑ k ∈ J, weight k * gain k ≤ ∑ k ∈ J, weight k * gain j := by
      exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hw k hk))
    _ = (∑ k ∈ J, weight k) * gain j := by rw [Finset.sum_mul]
    _ ≤ total * gain j := mul_le_mul_of_nonneg_right hsum (hgain j hj)

/-- The triangular weights have an exact finite arithmetic progression sum. -/
theorem twice_sum_triangular_weights (m : ℕ) (d w : ℝ) :
    2 * (∑ j ∈ range m, (d - ((j : ℝ) + 1) * w)) =
      (m : ℝ) * (2 * d - ((m : ℝ) + 1) * w) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ]
      push_cast
      nlinarith [ih]

/-- The total off-diagonal weight is at most `d² / w`. This is the
constant-preserving weight estimate used in the manuscript. -/
theorem twice_sum_triangular_weights_le (m : ℕ) (d w : ℝ) (hw : 0 < w) :
    2 * (∑ j ∈ range m, (d - ((j : ℝ) + 1) * w)) ≤ d ^ 2 / w := by
  rw [twice_sum_triangular_weights]
  apply (le_div_iff₀ hw).2
  have hm : (0 : ℝ) ≤ m := by positivity
  nlinarith [sq_nonneg (d - (m : ℝ) * w), mul_nonneg hm (sq_nonneg w)]

/-- The paper's window-energy estimate yields one shift with the same leading
constant; the explicit diagonal term remains visible. The energy estimate is
an assumption here and must be established from the concrete prime windows. -/
theorem weighted_window_energy_selects_shift (m : ℕ) (d w b C : ℝ)
    (gain : ℕ → ℝ) (hm : 0 < m) (hw : 0 < w) (hC : 0 ≤ C)
    (hfit : (m : ℝ) * w ≤ d)
    (hgain : ∀ j ∈ range m, 0 ≤ gain j)
    (henergy : d ^ 2 * b ^ 2 ≤ C * (d * b +
      ∑ j ∈ range m, 2 * (d - ((j : ℝ) + 1) * w) * gain j)) :
    ∃ j ∈ range m, d ^ 2 * b ^ 2 ≤ C * (d * b + (d ^ 2 / w) * gain j) := by
  have hnonempty : (range m).Nonempty := ⟨0, mem_range.mpr hm⟩
  have hweight : ∀ j ∈ range m, 0 ≤ 2 * (d - ((j : ℝ) + 1) * w) := by
    intro j hj
    have hjm : (j : ℝ) + 1 ≤ m := by
      exact_mod_cast (show j + 1 ≤ m by simpa using Nat.succ_le_of_lt (mem_range.mp hj))
    have hwcomp := mul_le_mul_of_nonneg_right hjm (le_of_lt hw)
    linarith
  have hsum : (∑ j ∈ range m, 2 * (d - ((j : ℝ) + 1) * w)) ≤ d ^ 2 / w := by
    rw [← Finset.mul_sum]
    exact twice_sum_triangular_weights_le m d w hw
  obtain ⟨j, hj, hjmax⟩ := exists_weighted_gain (range m)
    (fun j => 2 * (d - ((j : ℝ) + 1) * w)) gain (d ^ 2 / w)
    (∑ j ∈ range m, 2 * (d - ((j : ℝ) + 1) * w) * gain j)
    hnonempty hweight hsum le_rfl hgain
  refine ⟨j, hj, henergy.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  linarith

/-- Assemble the weighted-energy input with the sharp finite greedy engine.
The caller must prove the energy and diagonal bounds uniformly for every
unfinished source set. -/
theorem weighted_energy_greedy_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (J : Finset β) (cover : β → Finset α)
    (shift : ℕ → β) (threshold n m : ℕ) (d w C κ : ℝ)
    (hP : 0 < P.card) (ht : 0 < threshold) (hm : 0 < m)
    (hd : 0 < d) (hw : 0 < w) (hC : 0 < C) (hfit : (m : ℝ) * w ≤ d)
    (hshift : ∀ j ∈ range m, shift j ∈ J)
    (henergy : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      d ^ 2 * (A.card : ℝ) ^ 2 ≤ C * (d * A.card +
        ∑ j ∈ range m, 2 * (d - ((j : ℝ) + 1) * w) *
          ((A ∩ cover (shift j)).card : ℝ)))
    (hdiagonal : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      C * (d * A.card + (d ^ 2 / w) * (κ * (A.card : ℝ) ^ 2)) ≤
        d ^ 2 * (A.card : ℝ) ^ 2)
    (hbudget : (P.card : ℝ) / threshold - 1 < (n : ℝ) * ((P.card : ℝ) * κ)) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ n ∧ (P \ H.biUnion cover).card ≤ threshold := by
  apply finite_quadratic_greedy_reaches_threshold P J cover threshold n κ hP ht _ hbudget
  intro A hAP hlarge
  obtain ⟨j, hj, hjgain⟩ := weighted_window_energy_selects_shift m d w A.card C
    (fun j => ((A ∩ cover (shift j)).card : ℝ)) hm hw (le_of_lt hC) hfit
    (by intro j hj; positivity) (henergy A hAP hlarge)
  refine ⟨shift j, hshift j hj, ?_⟩
  have hfactor : 0 < C * (d ^ 2 / w) := by positivity
  have hdiag := hdiagonal A hAP hlarge
  nlinarith

end PrimeShifts
