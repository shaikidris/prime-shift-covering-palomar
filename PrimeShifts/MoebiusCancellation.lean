/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/AuxResults.lean,
revision 127b50e33f6033e2147921167a117af96d9ba4ea.
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Möbius cancellation on the divisors of a squarefree integer. -/

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Nat ArithmeticFunction Finset

namespace PrimeShifts

/-- Reindex a divisor sum supported on multiples of `k`. -/
theorem divisor_sum_mul_subst (k n : ℕ) {f : ℕ → ℝ}
    (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
    ∑ l ∈ n.divisors, f l =
      ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [ite_eq_right]
      intro h
      exact hkn ((Nat.dvd_mul_right k m).trans h)
    · intro l hl
      apply h l (dvd_of_mem_divisors hl)
      intro hkl
      exact hkn (hkl.trans (dvd_of_mem_divisors hl))
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l = k * m then f l else 0)
  · rw [sum_congr rfl]
    intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero]
      intro m _
      rw [ite_id]
    rw [sum_eq_single (l / k)]
    · simp [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply ite_eq_right
      revert hmlk
      contrapose!
      intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel]
      exact Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!
      intro _
      rw [mem_divisors]
      exact ⟨(Nat.div_dvd_of_dvd hkl).trans (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]
    intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero
      intro l hl
      rw [ite_eq_right]
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

/-- The Möbius sum over divisors of a squarefree integer above a fixed
divisor vanishes except at the top divisor. -/
theorem moebius_sum_above (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime,
        hmul]
      apply coprime_of_squarefree_mul
      rw [hmul]
      exact hm
    · intro d _ hdl
      rw [ite_eq_right hdl.symm, smul_zero]
    · intro h
      rw [mem_divisors] at h
      exact (h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩).elim
  · rw [ite_eq_right hl, sum_eq_zero]
    intro d hd
    rw [ite_eq_right, smul_zero]
    by_contra h
    rw [← h] at hd
    exact hl (dvd_of_mem_divisors hd)

/-- The same cancellation expressed as a sum over the divisors of a fixed
squarefree ambient integer, with real-valued summands. -/
theorem moebius_sum_between_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then ((μ d : ℤ) : ℝ) else 0) =
      if l = m then ((μ l : ℤ) : ℝ) else 0 := by
  have hm_sq : Squarefree m := Squarefree.squarefree_of_dvd hm hP
  have hsum : (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := moebius_sum_above l m hm_sq
  have hfilter := Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm
  norm_cast
  rw [← hsum, ← hfilter]
  simp_rw [Finset.sum_filter, ite_and]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp_all

end PrimeShifts
