module
public import PrimeShifts.SievePairUpper
public import PrimeShifts.TwoResidue
public import PrimeShifts.PairRemainder
@[expose] public section

/-! The optimized sieve applied to the two-shift product. -/

namespace PrimeShifts

/-- The sieve sum counts exactly the eligible original inputs. -/
theorem pairBoundingSieve_siftedSum (A B k z : ℕ) (hk : Even k) :
    (pairBoundingSieve A B k z hk).siftedSum =
      ∑ n ∈ Finset.Ico A B,
        if Nat.Coprime (primorial z) (n * (n + k)) then (1 : ℝ) else 0 := by
  unfold BoundingSieve.siftedSum
  change (∑ x ∈ (Finset.Ico A B).image (fun n => n * (n + k)),
    if Nat.Coprime (primorial z) x then (1 : ℝ) else 0) = _
  rw [Finset.sum_image fun a _ b _ h => (pairProduct_strictMono k).injective h]

/-- The two-shift sieve bound, conditional on the arithmetic remainder
estimate for the squarefree moduli used by the sieve. -/
theorem pairSieveBound (A B k z z₀ : ℕ) (hk : Even k) (hz₀ : 1 ≤ z₀)
    (hrem : ∀ d ∈ (pairBoundingSieve A B k z hk).prodPrimes.divisors,
      d ≤ z₀ ^ 2 → |(pairBoundingSieve A B k z hk).rem d| ≤ (d.divisors.card : ℝ)) :
    (∑ n ∈ Finset.Ico A B,
      if Nat.Coprime (primorial z) (n * (n + k)) then (1 : ℝ) else 0) ≤
      ((B - A : ℕ) : ℝ) / selbergDenom (pairBoundingSieve A B k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  have h := siftedSum_le_selbergOptW_power (pairBoundingSieve A B k z hk) hz₀ hrem
  rw [pairBoundingSieve_siftedSum] at h
  simpa only [pairBoundingSieve] using h

/-- The concrete sieve bound with its interval-remainder estimate proved. -/
theorem pairSieveBound_with_remainder (A B k z z₀ : ℕ) (hk : Even k)
    (hab : A ≤ B) (hz₀ : 1 ≤ z₀) :
    (∑ n ∈ Finset.Ico A B,
      if Nat.Coprime (primorial z) (n * (n + k)) then (1 : ℝ) else 0) ≤
      ((B - A : ℕ) : ℝ) / selbergDenom (pairBoundingSieve A B k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  apply pairSieveBound A B k z z₀ hk hz₀
  intro d hd _
  exact pairBoundingSieve_rem_le_divisors A B d k z hk hab
    ((pairBoundingSieve A B k z hk).squarefree_of_mem_divisors_prodPrimes hd)

end PrimeShifts
