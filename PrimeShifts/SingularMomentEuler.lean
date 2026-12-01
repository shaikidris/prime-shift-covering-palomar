module
public import PrimeShifts.PrimePairRealBlocks
@[expose] public section

/-! Divisor expansion and finite Euler bound for singular-factor moments. -/

namespace PrimeShifts
open Finset

/-- The prime-local increment for an integer moment. -/
noncomputable def momentIncrement (t p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) - 2))^t - 1

/-- The prime-local increment is nonnegative at odd primes. -/
theorem momentIncrement_nonneg (t p : ℕ) (hp : 2 < p) :
    0 ≤ momentIncrement t p := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hbase : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply (le_div_iff₀ (by linarith)).2
    linarith
  unfold momentIncrement
  have hpow := one_le_pow₀ hbase (n := t)
  linarith

/-- Expand the moment as a sum over sets of prime factors. -/
theorem singularFactor_moment_expansion (n t : ℕ) :
    singularFactor n ^ t =
      ∑ s ∈ (n.primeFactors.filter (2 < ·)).powerset,
        ∏ p ∈ s, momentIncrement t p := by
  unfold singularFactor
  rw [← Finset.prod_pow]
  calc
    _ = ∏ p ∈ n.primeFactors.filter (2 < ·), (1 + momentIncrement t p) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [momentIncrement]
    _ = _ := Finset.prod_one_add _

/-- The increment, extended by zero at primes at most two. -/
noncomputable def momentWeight (t p : ℕ) : ℝ :=
  if 2 < p then momentIncrement t p else 0

/-- Squarefree divisor coefficient in the moment expansion. -/
noncomputable def momentCoeff (t d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, momentWeight t p else 0

/-- Express the moment as a product over all prime factors. -/
theorem singularFactor_moment_product (n t : ℕ) :
    singularFactor n ^ t = ∏ p ∈ n.primeFactors, (1 + momentWeight t p) := by
  unfold singularFactor
  rw [← Finset.prod_pow, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : 2 < p
  · simp [h, momentWeight, momentIncrement]
  · simp [h, momentWeight]

/-- All divisor coefficients are nonnegative. -/
theorem momentCoeff_nonneg (t d : ℕ) : 0 ≤ momentCoeff t d := by
  unfold momentCoeff
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    unfold momentWeight
    split_ifs with hp2
    · exact momentIncrement_nonneg t p hp2
    · exact le_rfl
  · exact le_rfl

/-- Expand the moment exactly as a nonnegative divisor sum. -/
theorem singularFactor_moment_divisors (n t : ℕ) (hn : n ≠ 0) :
    singularFactor n ^ t = ∑ d ∈ n.divisors, momentCoeff t d := by
  rw [singularFactor_moment_product, Finset.prod_one_add]
  symm
  calc
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        ∏ p ∈ d.primeFactors, momentWeight t p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      simp [momentCoeff]
    _ = ∑ s ∈ n.primeFactors.powerset,
        ∏ p ∈ (∏ q ∈ s, q).primeFactors, momentWeight t p := by
      rw [Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
      simp_rw [Finset.prod_val, id_eq]
      change (∑ s ∈ n.primeFactorsList.toFinset.powerset,
        ∏ p ∈ (∏ q ∈ s, q).primeFactors, momentWeight t p) = _
      rw [Nat.toFinset_factors]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hprime : ∀ p ∈ s, p.Prime := by
        intro p hp
        exact Nat.prime_of_mem_primeFactors (hsub hp)
      rw [Nat.primeFactors_prod hprime]

/-- Bound an averaged divisor sum by counting multiples. -/
theorem divisor_sum_average_bound (N : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d) ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, f d / d := by
  have hdiv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∑ d ∈ n.divisors, f d) =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 := by
    have hn0 : n ≠ 0 := by have hh := (Finset.mem_Icc.mp hn).1; omega
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hd
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn0)
        have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd.1
        exact ⟨⟨hpos, le_trans hle (Finset.mem_Icc.mp hn).2⟩, hd.1⟩
      · exact fun h => ⟨h.2, hn0⟩
    · intro d hd
      rfl
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 :=
      Finset.sum_congr rfl hdiv
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * f d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
      rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / d) * f d := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ)) (hf d)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

/-- Expand a finite Euler product over squarefree divisors. -/
theorem squarefree_divisor_euler (n : ℕ) (hn : Squarefree n) (w : ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, w p) =
      ∏ p ∈ n.primeFactors, (1 + w p) := by
  rw [Finset.prod_one_add]
  calc
    _ = ∑ d ∈ n.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, w p := by
      apply Finset.sum_congr
      · ext d
        simp only [Finset.mem_filter]
        constructor
        · intro hd
          exact ⟨hd, Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hn⟩
        · exact And.left
      · intro d hd
        rfl
    _ = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ (∏ q ∈ s, q).primeFactors, w p := by
      rw [Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
      simp_rw [Finset.prod_val, id_eq]
      change (∑ s ∈ n.primeFactorsList.toFinset.powerset,
        ∏ p ∈ (∏ q ∈ s, q).primeFactors, w p) = _
      rw [Nat.toFinset_factors]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hprime : ∀ p ∈ s, p.Prime := by
        intro p hp
        exact Nat.prime_of_mem_primeFactors (hsub hp)
      rw [Nat.primeFactors_prod hprime]

/-- The squarefree coefficient divided by its modulus factors over primes. -/
theorem momentCoeff_divisor_product (t d : ℕ) (hd : Squarefree d) :
    momentCoeff t d / d = ∏ p ∈ d.primeFactors, momentWeight t p / p := by
  rw [momentCoeff, if_pos hd, Finset.prod_div_distrib]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

/-- Bound the full integer moment by a finite Euler product. -/
theorem singular_moment_euler_bound (N t : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, singularFactor n ^ t) ≤
      (N : ℝ) * ∏ p ∈ (primorial N).primeFactors, (1 + momentWeight t p / p) := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, singularFactor n ^ t) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, momentCoeff t d := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have hh := (Finset.mem_Icc.mp hn).1; omega
    exact singularFactor_moment_divisors n t hn0
  rw [hsum]
  apply le_trans (divisor_sum_average_bound N (momentCoeff t) (momentCoeff_nonneg t))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← squarefree_divisor_euler (primorial N) (_root_.squarefree_primorial N)]
  calc
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, momentCoeff t d / d := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hs : Squarefree d
      · simp [hs]
      · simp [momentCoeff, hs]
    _ ≤ ∑ d ∈ (primorial N).divisors, momentCoeff t d / d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hdI, hsq⟩ := Finset.mem_filter.mp hd
        have hdle := (Finset.mem_Icc.mp hdI).2
        exact Nat.mem_divisors.mpr ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial hdle),
          (primorial_pos N).ne'⟩
      · intro d hd hnot
        exact div_nonneg (momentCoeff_nonneg t d) (by positivity)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hs := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        (_root_.squarefree_primorial N)
      exact momentCoeff_divisor_product t d hs

end PrimeShifts
