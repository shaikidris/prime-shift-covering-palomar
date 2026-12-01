module
public import PrimeShifts.PairSieveBound
@[expose] public section

/-! Local Selberg weights and a squarefree lower bound for the denominator. -/

namespace PrimeShifts

/-- The local Selberg factor for the two-shift sieve. -/
theorem pairSelberg_prime (A B k z p : ℕ) (hk : Even k) (hp : p.Prime) :
    (pairBoundingSieve A B k z hk).selbergTerms p =
      if p ∣ k then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpf : p.primeFactors = {p} := by
    simpa only [pow_one] using Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) hp
  rw [BoundingSieve.selbergTerms_apply, hpf, Finset.prod_singleton]
  change pairDensity k p * (1 - pairDensity k p)⁻¹ = _
  rw [pairDensity_prime, card_pairRoots]
  by_cases h : p ∣ k
  · simp only [h, ite_true, Nat.cast_one]
    have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp2 : (p : ℝ) - 1 ≠ 0 := by
      have hpl : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    field_simp
  · have hp2nat : 2 < p := by
      have hpne : p ≠ 2 := by
        intro he
        apply h
        rw [he]
        exact even_iff_two_dvd.mp hk
      exact lt_of_le_of_ne hp.two_le hpne.symm
    have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp2 : (p : ℝ) - 2 ≠ 0 := by
      have hpl : (2 : ℝ) < p := by exact_mod_cast hp2nat
      linarith
    simp only [h, ite_false, Nat.cast_ofNat]
    field_simp

/-- Every sieve term dominates the corresponding local-density product. -/
theorem nu_le_selberg (s : BoundingSieve) (d : ℕ) (hd : d ∣ s.prodPrimes) :
    s.nu d ≤ s.selbergTerms d := by
  rw [BoundingSieve.selbergTerms_apply]
  have hn : 0 ≤ s.nu d := (s.nu_pos_of_dvd_prodPrimes hd).le
  have hprod : 1 ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
    apply Finset.one_le_prod₀
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ s.prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hnupos := s.nu_pos_of_prime p hpprime hpdvd
    have hnult := s.nu_lt_one_of_prime p hpprime hpdvd
    rw [one_le_inv₀ (by linarith)]
    linarith
  nlinarith

/-- The denominator dominates the squarefree root-count harmonic sum. -/
theorem pairDenom_ge_roots (A B k z z₀ : ℕ) (hk : Even k) :
    (∑ d ∈ (primorial z).divisors.filter (· ≤ z₀),
      (pairRootCount k d : ℝ) / d) ≤
        selbergDenom (pairBoundingSieve A B k z hk) z₀ := by
  unfold selbergDenom
  apply Finset.sum_le_sum
  intro d hd
  have hdvd : d ∣ primorial z := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdvd (_root_.squarefree_primorial z)
  have hh := nu_le_selberg (pairBoundingSieve A B k z hk) d hdvd
  change pairDensity k d ≤ _ at hh
  rwa [pairDensity_eq_rootCount_of_squarefree d k hsq] at hh

/-- The squarefree root count factors into one or two choices at each prime. -/
theorem rootCount_product (d k : ℕ) (hd : Squarefree d) :
    pairRootCount k d = ∏ p ∈ d.primeFactors, if p ∣ k then 1 else 2 := by
  rw [← (pairRootCount_mult k).prod_primeFactors hd]
  apply Finset.prod_congr rfl
  intro p hp
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [pairRootCount_apply, card_pairRoots]

/-- For a squarefree modulus coprime to the shift, every divisor corresponds
to one local root choice. -/
theorem rootCount_coprime (d k : ℕ) (hd : Squarefree d) (hcop : d.Coprime k) :
    pairRootCount k d = d.divisors.card := by
  rw [rootCount_product d k hd, ← ArithmeticFunction.sigma_zero_apply]
  rw [← (ArithmeticFunction.isMultiplicative_sigma (k := 0)).prod_primeFactors hd]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpnot : ¬p ∣ k := by
    intro hpk
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hg : p ∣ Nat.gcd d k := Nat.dvd_gcd hpd hpk
    rw [hcop] at hg
    exact hprime.not_dvd_one hg
  simp only [hpnot, ite_false]
  simpa using (ArithmeticFunction.sigma_zero_apply_prime_pow (p := p) (i := 1) hprime).symm

/-- When the sieving primorial reaches the cutoff, the lower bound runs
over every positive squarefree integer up to the cutoff. -/
theorem pairDenom_ge_squarefree (A B k z z₀ : ℕ) (hk : Even k) (hz : z₀ ≤ z) :
    (∑ d ∈ (Finset.Icc 1 z₀).filter Squarefree,
      (pairRootCount k d : ℝ) / d) ≤
        selbergDenom (pairBoundingSieve A B k z hk) z₀ := by
  apply le_trans _ (pairDenom_ge_roots A B k z z₀ hk)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hsq⟩
    have hle := (Finset.mem_Icc.mp hdI).2
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, (primorial_pos z).ne'⟩, hle⟩
    exact hsq.dvd_primorial.trans (primorial_dvd_primorial (hle.trans hz))
  · intro d hd hdnot
    positivity

/-- A two-divisor-weight lower bound on the part coprime to the shift. -/
theorem pairDenom_ge_coprime_divisors (A B k z z₀ : ℕ) (hk : Even k) (hz : z₀ ≤ z) :
    (∑ d ∈ (Finset.Icc 1 z₀).filter (fun d => Squarefree d ∧ d.Coprime k),
      (d.divisors.card : ℝ) / d) ≤
        selbergDenom (pairBoundingSieve A B k z hk) z₀ := by
  apply le_trans _ (pairDenom_ge_squarefree A B k z z₀ hk hz)
  calc
    _ = ∑ d ∈ (Finset.Icc 1 z₀).filter (fun d => Squarefree d ∧ d.Coprime k),
        (pairRootCount k d : ℝ) / d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hh := (Finset.mem_filter.mp hd).2
      rw [rootCount_coprime d k hh.1 hh.2]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        exact ⟨hd.1, hd.2.1⟩
      · intro d hd hnot
        positivity

end PrimeShifts
