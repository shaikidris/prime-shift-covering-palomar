module
public import PrimeShifts.SingularMomentTail
@[expose] public section

/-! Small-prime moment bounds and the prime-reciprocal input. -/

namespace PrimeShifts
open Finset

/-- Bound a singular-factor local base by a prime reciprocal and inverse-square correction. -/
theorem small_base_le_reciprocal (p : ℕ) (hp : p.Prime) :
    primeFactorBase p ≤ 1 + (1 : ℝ)/p + 6 / (p : ℝ)^2 := by
  by_cases hp2 : p = 2
  · subst p
    norm_num [primeFactorBase]
  · have hpn : 3 ≤ p := by have hh := hp.two_le; omega
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hpn
    have hp0 : (0 : ℝ) < p := by linarith
    have hp2pos : (0 : ℝ) < (p : ℝ)-2 := by linarith
    have hineq : 1 / ((p : ℝ)-2) ≤ 1 / p + 6 / (p : ℝ)^2 := by
      have hcmp : (p : ℝ) ≤ 3 * ((p : ℝ)-2) := by linarith
      have hsq : 0 < (p : ℝ)^2 := sq_pos_of_pos hp0
      have hpnz : (p : ℝ) ≠ 0 := ne_of_gt hp0
      have hp2nz : (p : ℝ)-2 ≠ 0 := ne_of_gt hp2pos
      have haux : 2 / ((p : ℝ) * ((p : ℝ)-2)) ≤ 6 / (p : ℝ)^2 := by
        apply (div_le_div_iff₀ (mul_pos hp0 hp2pos) hsq).2
        nlinarith
      have hid : 1 / ((p : ℝ)-2) = 1 / p + 2 / ((p : ℝ) * ((p : ℝ)-2)) := by
        field_simp
        <;> ring
      linarith
    unfold primeFactorBase
    rw [if_pos (by omega : 2 < p)]
    have heq : ((p : ℝ)-1)/((p : ℝ)-2) = 1 + 1 / ((p : ℝ)-2) := by
      have hne : (p : ℝ)-2 ≠ 0 := ne_of_gt hp2pos
      field_simp
      <;> ring
    linarith

/-- The sum of inverse squares over primes up to the cutoff is at most one. -/
theorem primorial_inverse_square_sum_le_one (N : ℕ) :
    (∑ p ∈ (primorial N).primeFactors, ((p : ℝ)^2)⁻¹) ≤ 1 := by
  have hsubset : (primorial N).primeFactors ⊆ Finset.Ioo 1 (N+1) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hpN := hprime.dvd_primorial_iff.mp hpdvd
    exact Finset.mem_Ioo.mpr ⟨hprime.one_lt, by omega⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun p _ _ => (inv_nonneg.mpr (sq_nonneg (p : ℝ))))
  have htail := sum_Ioo_inv_sq_le (α := ℝ) 1 (N+1)
  norm_num at htail
  exact hh.trans htail

/-- Bound the primorial singular factor in terms of the prime reciprocal sum. -/
theorem primorial_singular_le_exp_reciprocal (N : ℕ) :
    singularFactor (primorial N) ≤
      Real.exp ((∑ p ∈ (primorial N).primeFactors, (1 : ℝ) / p) + 6) := by
  let s := (primorial N).primeFactors
  let f : ℕ → ℝ := fun p => 1 / p + 6 / (p : ℝ)^2
  have hbase : singularFactor (primorial N) = ∏ p ∈ s, primeFactorBase p := by
    unfold singularFactor primeFactorBase
    rw [Finset.prod_filter]
  have hprod : (∏ p ∈ s, primeFactorBase p) ≤ ∏ p ∈ s, (1 + f p) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h := primeFactorBase_ge_one p
      linarith
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      simpa only [f, add_assoc] using small_base_le_reciprocal p hprime
  have hsum : (∑ p ∈ s, f p) ≤ (∑ p ∈ s, (1 : ℝ) / p) + 6 := by
    dsimp [f]
    rw [Finset.sum_add_distrib]
    have hsq := primorial_inverse_square_sum_le_one N
    have heq : (∑ p ∈ s, (6 : ℝ) / (p : ℝ)^2) =
        6 * ∑ p ∈ s, ((p : ℝ)^2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [heq]
    linarith
  have hexp := Real.prod_one_add_le_exp_sum s (f := f) (by intro p; dsimp [f]; positivity)
  rw [hbase]
  exact hprod.trans (hexp.trans (Real.exp_le_exp.mpr hsum))

/-- A Mertens-type reciprocal upper bound implies logarithmic singular-factor growth. -/
theorem primorial_singular_log_of_reciprocal (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (N : ℕ) (hN : 2 ≤ N) :
    singularFactor (primorial N) ≤ Real.exp (C+6) * Real.log N := by
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log N := Real.log_pos hNreal
  have hrec := hM N hN
  have h := primorial_singular_le_exp_reciprocal N
  calc
    _ ≤ Real.exp ((∑ p ∈ (primorial N).primeFactors, (1 : ℝ) / p) + 6) := h
    _ ≤ Real.exp (Real.log (Real.log N) + (C+6)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log hlog]; ring

/-- The desired integer moment bound follows from the stated reciprocal input. -/
theorem singular_moment_log_of_reciprocal (C : ℝ)
    (hM : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C)
    (N t : ℕ) (ht : 2 ≤ t) :
    (∑ n ∈ Finset.Icc 1 N, singularFactor n ^ t) ≤
      (N : ℝ) * ((Real.exp (C+6) * Real.log (t+1))^t * Real.exp 8) := by
  have hp := primorial_singular_log_of_reciprocal C hM (t+1) (by omega)
  have hpow : (singularFactor (primorial (t+1)))^t ≤
      (Real.exp (C+6) * Real.log (t+1))^t :=
    by simpa only [Nat.cast_add, Nat.cast_one] using
      (pow_le_pow_left₀ (singularFactor_pos _).le hp t)
  have hm := singular_moment_bounded_by_small_primes N t ht
  exact hm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity))

/-- Translate the usual Mertens reciprocal bound to the primorial indexing used here. -/
theorem prime_reciprocal_input_of_mertens_bound
    (hM : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (∑ p ∈ (primorial N).primeFactors, (1 : ℝ)/p) ≤ Real.log (Real.log N) + C := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨C, ?_⟩
  intro N hN
  have hnr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h := hC (N : ℝ) hnr
  simp only [Nat.floor_natCast] at h
  have hset : (primorial N).primeFactors = (Ioc 0 N).filter Nat.Prime := by
    rw [primeFactors_primorial]
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hle, hp⟩
      exact ⟨⟨hp.pos, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hle, hp⟩
  rw [hset]
  have hh := le_abs_self ((∑ p ∈ Ioc 0 N with p.Prime, (1 : ℝ)/p) - Real.log (Real.log N))
  linarith

end PrimeShifts
