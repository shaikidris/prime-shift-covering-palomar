module
public import PrimeShifts.ResidueInterval
@[expose] public section

/-! Counting pair roots in intervals and bounding the sieve remainder. -/

namespace PrimeShifts
open Finset

/-- Count divisible inputs by their residue among the roots. -/
theorem pairRoots_interval_fibers (A B d k : ℕ) [NeZero d] :
    ({n ∈ Ico A B | d ∣ n * (n + k)}.card) =
      ∑ x ∈ pairRoots d k, ({n ∈ Ico A B | n ≡ x.val [MOD d]}.card) := by
  classical
  have hf (x : ZMod d) :
      {n ∈ Ico A B | n ≡ x.val [MOD d]} = {n ∈ (Ico A B : Finset ℕ) | ((n : ℕ) : ZMod d) = x} := by
    ext n
    simp only [mem_filter]
    congr 1
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [hf]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext n
  simp only [mem_filter, pairRoots, mem_univ, true_and]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_mul, Nat.cast_add]

/-- The total interval discrepancy is at most the number of roots. -/
theorem pairRoots_interval_error (A B d k : ℕ) [NeZero d] (hab : A ≤ B) :
    |(({n ∈ Ico A B | d ∣ n * (n + k)}.card : ℕ) : ℚ) -
      ((pairRoots d k).card : ℚ) * (((B - A : ℕ) : ℚ) / d)| ≤
        ((pairRoots d k).card : ℚ) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [pairRoots_interval_fibers]
  push_cast
  calc
    _ = |∑ x ∈ pairRoots d k,
        ((({n ∈ Ico A B | n ≡ x.val [MOD d]}.card : ℕ) : ℚ) -
          (((B - A : ℕ) : ℚ) / d))| := by
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ ∑ x ∈ pairRoots d k,
        |((({n ∈ Ico A B | n ≡ x.val [MOD d]}.card : ℕ) : ℚ) -
          (((B - A : ℕ) : ℚ) / d))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ pairRoots d k, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact residue_count_error A B d x.val hab hd
    _ = _ := by simp

/-- The sieve multiplicity sum is the cardinality of divisible inputs. -/
theorem pairBoundingSieve_multSum_card (A B d k z : ℕ) (hk : Even k) :
    (pairBoundingSieve A B k z hk).multSum d =
      (({n ∈ Ico A B | d ∣ n * (n + k)}.card : ℕ) : ℝ) := by
  rw [pairBoundingSieve_multSum]
  simp [← Finset.sum_filter]


/-- The concrete two-shift sieve remainder is bounded by the divisor count. -/
theorem pairBoundingSieve_rem_le_divisors (A B d k z : ℕ) (hk : Even k) (hab : A ≤ B)
    (hd : Squarefree d) :
    |(pairBoundingSieve A B k z hk).rem d| ≤ (d.divisors.card : ℝ) := by
  letI : NeZero d := ⟨hd.ne_zero⟩
  have hq := pairRoots_interval_error A B d k hab
  have hr : |(({n ∈ Ico A B | d ∣ n * (n + k)}.card : ℕ) : ℝ) -
      ((pairRoots d k).card : ℝ) * (((B - A : ℕ) : ℝ) / d)| ≤
        ((pairRoots d k).card : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using hc
  have hc : ((pairRoots d k).card : ℝ) ≤ (d.divisors.card : ℝ) := by
    have h := pairRootCount_le_card_divisors d k hd
    rw [pairRootCount_apply] at h
    exact_mod_cast h
  apply le_trans _ hc
  rw [BoundingSieve.rem, pairBoundingSieve_multSum_card]
  change |(({n ∈ Ico A B | d ∣ n * (n + k)}.card : ℕ) : ℝ) -
    pairDensity k d * ((B - A : ℕ) : ℝ)| ≤ _
  rw [pairDensity_eq_rootCount_of_squarefree d k hd, pairRootCount_apply]
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hr

end PrimeShifts
