module
public import PrimeShifts.WindowEnergy
@[expose] public section

/-! Regrouping the window energy by the direction of source pairs. -/

namespace PrimeShifts
open Finset

/-- A symmetric pair sum consists of its diagonal and twice its increasing
pairs. The statement is finite and does not assume a prime distribution. -/
theorem symmetric_pair_sum_split {α : Type*} [LinearOrder α]
    (A : Finset α) (f : α → α → ℕ) (hsymm : ∀ p q, f p q = f q p) :
    (∑ p ∈ A, ∑ q ∈ A, f p q) =
      (∑ p ∈ A, f p p) + 2 * (∑ p ∈ A, ∑ q ∈ A, if p < q then f p q else 0) := by
  classical
  have hpoint : ∀ p q, f p q = (if p = q then f p p else 0) +
      (if p < q then f p q else 0) + (if q < p then f q p else 0) := by
    intro p q
    rcases lt_trichotomy p q with hpq | heq | hqp
    · simp [hpq, ne_of_lt hpq, not_lt_of_ge hpq.le]
    · subst q; simp
    · simp [hqp, ne_of_gt hqp, not_lt_of_ge hqp.le, hsymm]
  have hsum : (∑ p ∈ A, ∑ q ∈ A, f p q) =
      ∑ p ∈ A, ∑ q ∈ A, ((if p = q then f p p else 0) +
        (if p < q then f p q else 0) + (if q < p then f q p else 0)) := by
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    exact hpoint p q
  rw [hsum]
  simp only [sum_add_distrib]
  have hdiag : (∑ p ∈ A, ∑ q ∈ A, if p = q then f p p else 0) =
      ∑ p ∈ A, f p p := by
    apply sum_congr rfl
    intro p hp
    simp [hp]
  have hreverse : (∑ p ∈ A, ∑ q ∈ A, if q < p then f q p else 0) =
      ∑ p ∈ A, ∑ q ∈ A, if p < q then f p q else 0 := by
    rw [sum_comm]
  rw [hdiag, hreverse]
  omega

/-- Same-residue overlap between two windows. -/
def residueWindowOverlap (d w : ℕ) (p q : ℤ) : ℕ :=
  if p % (w : ℤ) = q % (w : ℤ) then (Ico p (p + d) ∩ Ico q (q + d)).card else 0

theorem residue_window_overlap_symm (d w : ℕ) (p q : ℤ) :
    residueWindowOverlap d w p q = residueWindowOverlap d w q p := by
  simp only [residueWindowOverlap, eq_comm, Finset.inter_comm]

/-- The diagonal contributes one full window for each source. -/
theorem residue_window_overlap_diag (d w : ℕ) (p : ℤ) :
    residueWindowOverlap d w p p = d := by
  simp only [residueWindowOverlap, ↓reduceIte, Finset.inter_self]
  have h := Int.card_Ico_of_le (a := p) (b := p + d) (by omega)
  have h' : ((Ico p (p + d)).card : ℤ) = (d : ℤ) := by linarith
  exact_mod_cast h'

/-- In the forward direction the overlap is the truncated triangular
weight `d - (q-p)`, provided the two sources share a residue. -/
theorem residue_window_overlap_forward (d w : ℕ) (p q : ℤ) (hpq : p ≤ q) :
    residueWindowOverlap d w p q =
      if p % (w : ℤ) = q % (w : ℤ) then ((d : ℤ) - (q - p)).toNat else 0 := by
  unfold residueWindowOverlap
  split_ifs with hmod
  · have h := integer_windows_overlap p (q - p) d (by omega)
    have heq : p + (q - p) = q := by omega
    rw [heq] at h
    have hnat := congrArg Int.toNat h
    by_cases hpos : 0 ≤ (d : ℤ) - (q - p)
    · simpa [max_eq_right hpos] using hnat
    · have hz : ((d : ℤ) - (q - p)).toNat = 0 := Int.toNat_of_nonpos (by omega)
      simpa [max_eq_left (show (d : ℤ) - (q - p) ≤ 0 by omega), hz] using hnat
  · rfl

theorem moving_window_collisions_split (A : Finset ℤ) (d w : ℕ) :
    (movingWindowCollisions A d w).card = A.card * d +
      2 * (∑ p ∈ A, ∑ q ∈ A, if p < q then residueWindowOverlap d w p q else 0) := by
  rw [moving_window_collisions_eq_pair_overlaps]
  change (∑ p ∈ A, ∑ q ∈ A, residueWindowOverlap d w p q) = _
  rw [symmetric_pair_sum_split A (residueWindowOverlap d w) (residue_window_overlap_symm d w)]
  simp [residue_window_overlap_diag]

/-- The collision count is the diagonal plus twice the sum of triangular
weights over forward pairs in the same residue class. -/
theorem moving_window_collisions_triangular (A : Finset ℤ) (d w : ℕ) :
    (movingWindowCollisions A d w).card = A.card * d +
      2 * (∑ p ∈ A, ∑ q ∈ A,
        if p < q ∧ p % (w : ℤ) = q % (w : ℤ) then
          ((d : ℤ) - (q - p)).toNat else 0) := by
  rw [moving_window_collisions_split]
  congr 2
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  by_cases hpq : p < q
  · simp only [hpq, ↓reduceIte, true_and]
    exact residue_window_overlap_forward d w p q (le_of_lt hpq)
  · simp [hpq]

/-- The concrete energy inequality in forward-pair form. -/
theorem moving_window_triangular_energy_lower (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.card * d) ^ 2 ≤ (Ico a (b + (d : ℤ))).card * w.totient *
      (A.card * d + 2 * (∑ p ∈ A, ∑ q ∈ A,
        if p < q ∧ p % (w : ℤ) = q % (w : ℤ) then
          ((d : ℤ) - (q - p)).toNat else 0)) := by
  simpa only [moving_window_collisions_triangular] using
    moving_window_collision_lower A a b d w hw hA hred

end PrimeShifts
