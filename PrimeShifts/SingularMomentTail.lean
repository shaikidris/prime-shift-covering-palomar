module
public import PrimeShifts.SingularMomentEuler
public import Mathlib.Analysis.PSeries
@[expose] public section

/-! Small-prime reduction and uniform tail bound for the moment Euler product. -/

namespace PrimeShifts

/-- Bound the prime-local increment when the prime exceeds the moment order. -/
theorem moment_increment_large (t p : ℕ) (hp : 2 < p) (ht : t ≤ p-2) :
    momentIncrement t p ≤ 2 * t / ((p : ℝ)-2) := by
  let x : ℝ := 1 / ((p : ℝ)-2)
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have htR : (t : ℝ) ≤ (p : ℝ)-2 := by
    have hh : (t : ℝ) ≤ ((p-2 : ℕ) : ℝ) := by exact_mod_cast ht
    rw [Nat.cast_sub (by omega : 2 ≤ p)] at hh
    norm_num at hh ⊢
    exact hh
  have htx0 : 0 ≤ (t : ℝ) * x := by positivity
  have htx1 : (t : ℝ) * x ≤ 1 := by
    dsimp [x]
    rw [mul_one_div, div_le_one (by linarith)]
    exact htR
  have hb : ((p : ℝ)-1) / ((p : ℝ)-2) = 1+x := by
    dsimp [x]
    have hd : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    <;> ring
  have hpow : (1+x)^t ≤ Real.exp ((t : ℝ)*x) := by
    calc
      _ ≤ (Real.exp x)^t := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
      _ = _ := by rw [← Real.exp_nat_mul]
  have hneg : 0 ≤ Real.exp ((t : ℝ)*x)-1 := by
    have hh : Real.exp 0 ≤ Real.exp ((t : ℝ)*x) := Real.exp_le_exp.mpr htx0
    simpa using hh
  have hexp := Real.abs_exp_sub_one_le (x := (t : ℝ)*x) (by simpa [abs_of_nonneg htx0] using htx1)
  rw [abs_of_nonneg hneg, abs_of_nonneg htx0] at hexp
  unfold momentIncrement
  rw [hb]
  dsimp [x] at *
  simp only [div_eq_mul_inv] at *
  nlinarith

/-- The large-prime Euler increment is bounded by four times the moment divided by the prime squared. -/
theorem moment_weight_tail_bound (t p : ℕ) (ht : 2 ≤ t) (hp : t+2 ≤ p) :
    momentWeight t p / p ≤ 4 * (t : ℝ) / (p : ℝ)^2 := by
  have hp2 : 2 < p := by omega
  have hp4 : 4 ≤ p := by omega
  have htp : t ≤ p-2 := by omega
  have hinc := moment_increment_large t p hp2 htp
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hden : (0 : ℝ) < p := by linarith
  have hden2 : (0 : ℝ) < (p : ℝ)-2 := by linarith
  have hcmp : 1 / ((p : ℝ)-2) ≤ 2 / (p : ℝ) := by
    apply (div_le_div_iff₀ hden2 hden).2
    linarith
  have ht0 : (0 : ℝ) ≤ 2 * t := by positivity
  have hh := mul_le_mul_of_nonneg_left hcmp ht0
  have hfinal : 2 * (t : ℝ) / ((p : ℝ)-2) ≤ 4 * t / (p : ℝ) := by
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith
  have hbound := hinc.trans hfinal
  have hdiv := div_le_div_of_nonneg_right hbound hden.le
  have hpow : 4 * (t : ℝ) / p / p = 4 * t / (p : ℝ)^2 := by ring
  unfold momentWeight
  rw [if_pos hp2]
  simpa only [hpow] using hdiv

/-- The extended prime-local increment is nonnegative. -/
theorem moment_weight_nonneg (t p : ℕ) : 0 ≤ momentWeight t p := by
  unfold momentWeight
  split_ifs with h
  · exact momentIncrement_nonneg t p h
  · exact le_rfl

/-- The large-prime tail increment sum is at most eight. -/
theorem tail_sum_le_eight (t N : ℕ) (ht : 2 ≤ t) :
    (∑ p ∈ (Finset.Icc (t+2) N), momentWeight t p / p) ≤ 8 := by
  have hI : Finset.Icc (t+2) N = Finset.Ioo (t+1) (N+1) := by ext p; simp; omega
  have hsq : (∑ p ∈ Finset.Icc (t+2) N, ((p : ℝ)^2)⁻¹) ≤ 2 / ((t : ℝ)+2) := by
    rw [hI]
    have hh := sum_Ioo_inv_sq_le (α := ℝ) (t+1) (N+1)
    norm_num only [Nat.cast_add, Nat.cast_one] at hh
    convert hh using 1 <;> ring
  have hsum : (∑ p ∈ Finset.Icc (t+2) N, momentWeight t p / p) ≤
      (4 * (t : ℝ)) * ∑ p ∈ Finset.Icc (t+2) N, ((p : ℝ)^2)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpge := (Finset.mem_Icc.mp hp).1
    have hh := moment_weight_tail_bound t p ht hpge
    simpa only [div_eq_mul_inv] using hh
  have ht0 : (0 : ℝ) ≤ 4 * t := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsq ht0
  have hquot : (4 * (t : ℝ)) * (2 / ((t : ℝ)+2)) ≤ 8 := by
    have htR : (0 : ℝ) ≤ t := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show (0 : ℝ) < (t : ℝ)+2 by positivity)).2
    nlinarith
  exact hsum.trans (hmul.trans hquot)

/-- The large-prime Euler product is at most exp eight. -/
theorem tail_product_le_exp_eight (t N : ℕ) (ht : 2 ≤ t) :
    (∏ p ∈ ((primorial N).primeFactors.filter (fun p => t+2 ≤ p)),
      (1 + momentWeight t p / p)) ≤ Real.exp 8 := by
  let s := (primorial N).primeFactors.filter (fun p => t+2 ≤ p)
  have hsum : (∑ p ∈ s, momentWeight t p / p) ≤ 8 := by
    apply le_trans _ (tail_sum_le_eight t N ht)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hpprime := Nat.prime_of_mem_primeFactors hpf.1
      have hpdvd := Nat.dvd_of_mem_primeFactors hpf.1
      exact Finset.mem_Icc.mpr ⟨hpf.2, hpprime.dvd_primorial_iff.mp hpdvd⟩
    · intro p hp hn
      exact div_nonneg (moment_weight_nonneg t p) (by positivity)
  have hprod := Real.prod_one_add_le_exp_sum s
    (f := fun p => momentWeight t p / p) (fun p => div_nonneg (moment_weight_nonneg t p) (by positivity))
  exact hprod.trans (Real.exp_le_exp.mpr hsum)

/-- Each small-prime Euler factor is bounded by the local singular factor to the moment order. -/
theorem small_prime_factor_le (t p : ℕ) (hp : p.Prime) :
    1 + momentWeight t p / p ≤
      (if 2 < p then ((p : ℝ)-1)/((p : ℝ)-2) else 1)^t := by
  by_cases h : 2 < p
  · have hweight : 0 ≤ momentIncrement t p := momentIncrement_nonneg t p h
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hp0 : (0 : ℝ) < p := by linarith
    have hdiv : momentIncrement t p / p ≤ momentIncrement t p := by
      apply (div_le_self hweight hpR)
    simp only [momentWeight, h, ite_true]
    unfold momentIncrement at hdiv ⊢
    linarith
  · simp [momentWeight, h]

/-- The singular-factor local base, with value one at primes at most two. -/
noncomputable def primeFactorBase (p : ℕ) : ℝ :=
  if 2 < p then ((p : ℝ)-1)/((p : ℝ)-2) else 1

/-- Every local base is at least one. -/
theorem primeFactorBase_ge_one (p : ℕ) : 1 ≤ primeFactorBase p := by
  unfold primeFactorBase
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h
    apply (le_div_iff₀ (by linarith)).2
    linarith
  · rfl

/-- The small-prime Euler product is bounded by the primorial singular factor. -/
theorem small_product_bound (t N : ℕ) :
    (∏ p ∈ ((primorial N).primeFactors.filter (fun p => p ≤ t+1)),
      (1 + momentWeight t p / p)) ≤ (singularFactor (primorial (t+1)))^t := by
  let s := (primorial N).primeFactors.filter (fun p => p ≤ t+1)
  let u := (primorial (t+1)).primeFactors
  have hsmall : (∏ p ∈ s, (1 + momentWeight t p / p)) ≤
      ∏ p ∈ s, (primeFactorBase p)^t := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h := moment_weight_nonneg t p
      positivity
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact small_prime_factor_le t p hprime
  have hsubset : s ⊆ u := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hh.1
    exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_primorial_iff.mpr hh.2,
      (primorial_pos (t+1)).ne'⟩
  have hprod : (∏ p ∈ s, (primeFactorBase p)^t) ≤ ∏ p ∈ u, (primeFactorBase p)^t := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hsubset
    · intro p hp
      exact pow_nonneg (le_trans (by norm_num) (primeFactorBase_ge_one p)) _
    · intro p hp hnot
      exact one_le_pow₀ (primeFactorBase_ge_one p)
  have heq : (∏ p ∈ u, (primeFactorBase p)^t) = (singularFactor (primorial (t+1)))^t := by
    rw [Finset.prod_pow]
    congr 1
    unfold singularFactor primeFactorBase
    rw [Finset.prod_filter]
  exact hsmall.trans (hprod.trans_eq heq)

/-- Reduce the full Euler product to the small-prime singular factor. -/
theorem moment_euler_split_bound (t N : ℕ) (ht : 2 ≤ t) :
    (∏ p ∈ (primorial N).primeFactors, (1 + momentWeight t p / p)) ≤
      (singularFactor (primorial (t+1)))^t * Real.exp 8 := by
  let s := (primorial N).primeFactors
  let f : ℕ → ℝ := fun p => 1 + momentWeight t p / p
  have hprod : (∏ p ∈ s, f p) =
      (∏ p ∈ s.filter (fun p => p ≤ t+1), f p) *
        (∏ p ∈ s.filter (fun p => t+2 ≤ p), f p) := by
    calc
      _ = (∏ p ∈ s.filter (fun p => p ≤ t+1), f p) *
          (∏ p ∈ s.filter (fun p => ¬ p ≤ t+1), f p) :=
        (Finset.prod_filter_mul_prod_filter_not s (fun p => p ≤ t+1) f).symm
      _ = _ := by
        congr 1
        apply Finset.prod_congr
        · ext p
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨hp, hpcond⟩ <;> exact ⟨hp, by omega⟩
        · intro p hp
          rfl
  rw [hprod]
  have hs := small_product_bound t N
  have hl := tail_product_le_exp_eight t N ht
  have hleft : (0 : ℝ) ≤ ∏ p ∈ s.filter (fun p => t+2 ≤ p), f p := by
    apply Finset.prod_nonneg
    intro p hp
    have hweight := moment_weight_nonneg t p
    dsimp [f]
    positivity
  have hright : (0 : ℝ) ≤ (singularFactor (primorial (t+1)))^t :=
    pow_nonneg (singularFactor_pos _).le _
  exact mul_le_mul hs hl hleft hright

/-- Bound the total integer moment using only the small-prime singular factor. -/
theorem singular_moment_bounded_by_small_primes (N t : ℕ) (ht : 2 ≤ t) :
    (∑ n ∈ Finset.Icc 1 N, singularFactor n ^ t) ≤
      (N : ℝ) * ((singularFactor (primorial (t+1)))^t * Real.exp 8) := by
  exact (singular_moment_euler_bound N t).trans
    (mul_le_mul_of_nonneg_left (moment_euler_split_bound t N ht) (by positivity))

end PrimeShifts
