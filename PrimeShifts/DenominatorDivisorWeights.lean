module
public import PrimeShifts.PairDenominator
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section

/-! Two-variable weights for the Selberg denominator. -/

namespace PrimeShifts
open Finset

/-- A simple bound for the number of prime-power splits. -/
lemma nat_succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

/-- Bound prime-power splits at primes not dividing the shift. -/
theorem two_branch_geom (p M : ℕ) (hp : 2 < p) :
    (∑ e ∈ Ico 1 (M+1), ((e + 1 : ℕ) : ℝ) / (p : ℝ)^e) ≤
      2 / ((p : ℝ)-2) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) ≤ 2 / p := by positivity
  have hq1 : (2 : ℝ) / p < 1 := (div_lt_one hp0).2 hpR
  calc
    _ ≤ ∑ e ∈ Ico 1 (M+1), ((2 : ℝ) / p)^e := by
      apply sum_le_sum
      intro e he
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast nat_succ_le_two_pow e
    _ ≤ (2 / (p : ℝ)) ^ 1 / (1 - 2 / p) :=
      geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = _ := by
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
      have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp

/-- Bound prime-power splits at primes dividing the shift. -/
theorem one_branch_geom (p M : ℕ) (hp : 1 < p) :
    (∑ e ∈ Ico 1 (M+1), (1 : ℝ) / (p : ℝ)^e) ≤
      1 / ((p : ℝ)-1) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hq1 : (1 : ℝ) / p < 1 := (div_lt_one hp0).2 hpR
  calc
    _ = ∑ e ∈ Ico 1 (M+1), ((1 : ℝ) / p)^e := by simp
    _ ≤ (1 / (p : ℝ)) ^ 1 / (1 - 1 / p) :=
      geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = _ := by
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp

/-- The two-variable harmonic sum supplies a squared logarithm. -/
theorem double_harmonic_lower (m k : ℕ) (hk0 : k ≠ 0) :
    (Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k) ≤
      ∑ a ∈ Icc 1 m, ∑ b ∈ (Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k),
        (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ)) := by
  have hl : 0 ≤ Real.log ((m : ℝ) + 1) := by
    apply Real.log_nonneg
    have hm : (0 : ℝ) ≤ m := by positivity
    linarith
  have hf : 0 < 2 * singularFactor k := mul_pos (by norm_num) (singularFactor_pos k)
  have ha : Real.log ((m : ℝ) + 1) ≤
      ∑ a ∈ Icc 1 m, (1 : ℝ) / (a : ℝ) := by
    have h := PrimeShifts.log_add_one_le_harmonic m
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h
  have hb := coprime_odd_harmonic_lower m k hk0
  have hb0 : 0 ≤ Real.log ((m : ℝ) + 1) / (2 * singularFactor k) := div_nonneg hl hf.le
  have ha0 : 0 ≤ ∑ a ∈ Icc 1 m, (1 : ℝ) / (a : ℝ) := by positivity
  have hm := mul_le_mul ha hb hb0 ha0
  have hid : Real.log ((m : ℝ) + 1) *
      (Real.log ((m : ℝ) + 1) / (2 * singularFactor k)) =
      (Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k) := by ring
  rw [hid] at hm
  convert hm using 1
  rw [Finset.sum_mul_sum]

/-- The local prime-power splitting sum is bounded by the sieve factor. -/
theorem pair_local_power_sum_le (A B k z p M : ℕ) (hk : Even k) (hp : p.Prime) :
    (∑ e ∈ Ico 1 (M+1),
      ((if p ∣ k then 1 else e+1 : ℕ) : ℝ) / (p : ℝ)^e) ≤
        (pairBoundingSieve A B k z hk).selbergTerms p := by
  rw [pairSelberg_prime A B k z p hk hp]
  by_cases h : p ∣ k
  · simp only [h, ite_true, Nat.cast_one]
    exact one_branch_geom p M hp.one_lt
  · simp only [h, ite_false]
    have hpgt : 2 < p := by
      have hpne : p ≠ 2 := by
        intro heq
        apply h
        rw [heq]
        exact even_iff_two_dvd.mp hk
      exact lt_of_le_of_ne hp.two_le hpne.symm
    exact two_branch_geom p M hpgt

/-- The product of prime-power splitting sums is bounded by the Selberg term. -/
theorem local_products_le (A B k z d M : ℕ) (hk : Even k)
    (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, ∑ e ∈ Ico 1 (M+1),
      ((if p ∣ k then 1 else e+1 : ℕ) : ℝ) / (p : ℝ)^e) ≤
        (pairBoundingSieve A B k z hk).selbergTerms d := by
  rw [← ((pairBoundingSieve A B k z hk).selbergTerms_isMultiplicative).prod_primeFactors hd]
  apply Finset.prod_le_prod₀
  · intro p hp
    apply Finset.sum_nonneg
    intro e he
    positivity
  · intro p hp
    exact pair_local_power_sum_le A B k z p M hk (Nat.prime_of_mem_primeFactors hp)

end PrimeShifts
