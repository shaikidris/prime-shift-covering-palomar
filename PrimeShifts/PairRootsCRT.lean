module
public import PrimeShifts.TwoResidue
@[expose] public section

/-! Root counts for the two-shift sieve over squarefree moduli. -/

namespace PrimeShifts

noncomputable def pairRootCount (k : ℕ) : ArithmeticFunction ℕ where
  toFun n := if h : n = 0 then 0 else @pairRoots n k ⟨h⟩ |>.card
  map_zero' := by simp

theorem pairRootCount_apply (n k : ℕ) [hn : NeZero n] :
    pairRootCount k n = (pairRoots n k).card := by
  simp [pairRootCount, NeZero.ne n]

theorem pairRootCount_mult (k : ℕ) : (pairRootCount k).IsMultiplicative := by
  constructor
  · rw [pairRootCount_apply]
    have hh : pairRoots 1 k = Finset.univ := by
      ext x
      simp [pairRoots, Subsingleton.elim x 0]
    rw [hh]
    simp
  · intro m n h
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hn : n = 0
    · subst n
      simp
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    rw [pairRootCount_apply, pairRootCount_apply, pairRootCount_apply]
    exact card_pairRoots_mul m n k h

theorem pairDensity_eq_rootCount_of_squarefree (d k : ℕ) (hd : Squarefree d) :
    pairDensity k d = (pairRootCount k d : ℝ) / d := by
  calc
    pairDensity k d = ∏ p ∈ d.primeFactors, pairDensity k p :=
      ((pairDensity_multiplicative k).prod_primeFactors hd).symm
    _ = ∏ p ∈ d.primeFactors, ((pairRootCount k p : ℝ) / p) := by
      apply Finset.prod_congr rfl
      intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [pairRootCount_apply, pairDensity_prime]
    _ = (∏ p ∈ d.primeFactors, (pairRootCount k p : ℝ)) /
        ∏ p ∈ d.primeFactors, (p : ℝ) := by rw [Finset.prod_div_distrib]
    _ = (pairRootCount k d : ℝ) / d := by
      rw [← Nat.cast_prod, (pairRootCount_mult k).prod_primeFactors hd,
        ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

/-- A squarefree modulus has no more pair roots than divisors. -/
theorem pairRootCount_le_card_divisors (d k : ℕ) (hd : Squarefree d) :
    pairRootCount k d ≤ d.divisors.card := by
  rw [← (pairRootCount_mult k).prod_primeFactors hd]
  rw [← ArithmeticFunction.sigma_zero_apply]
  rw [← (ArithmeticFunction.isMultiplicative_sigma (k := 0)).prod_primeFactors hd]
  apply Finset.prod_le_prod'
  intro p hp
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [pairRootCount_apply, card_pairRoots]
  have hs : ArithmeticFunction.sigma 0 p = 2 := by
    simpa using (ArithmeticFunction.sigma_zero_apply_prime_pow (p := p) (i := 1)
      (Nat.prime_of_mem_primeFactors hp))
  rw [hs]
  split_ifs <;> omega

end PrimeShifts
