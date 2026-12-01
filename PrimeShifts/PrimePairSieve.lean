module
public import PrimeShifts.PairDenominator
@[expose] public section

/-! Prime pair counts controlled by the concrete two-shift sieve. -/

namespace PrimeShifts

/-- A prime beyond the sieve cutoff is coprime to the primorial. -/
lemma prime_coprime_primorial (p z : ℕ) (hp : p.Prime) (hz : z < p) :
    (primorial z).Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  exact (not_le_of_gt hz) (hp.dvd_primorial_iff.mp h)

/-- Prime pairs in a block above the cutoff satisfy the concrete sieve bound. -/
theorem pairPrime_count_bound (A B k z z₀ : ℕ) (hk : Even k)
    (hab : A ≤ B) (hzA : z < A) (hz₀ : 1 ≤ z₀) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n + k).Prime}.card : ℕ) : ℝ) ≤
      ((B - A : ℕ) : ℝ) / selbergDenom (pairBoundingSieve A B k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  apply le_trans _ (pairSieveBound_with_remainder A B k z z₀ hk hab hz₀)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime ∧ (n + k).Prime
  · have hnA := (Finset.mem_Ico.mp hn).1
    have hzn : z < n := lt_of_lt_of_le hzA hnA
    have hznk : z < n + k := lt_of_lt_of_le hzn (Nat.le_add_right n k)
    have hcop : (primorial z).Coprime (n * (n+k)) :=
      Nat.Coprime.mul_right (prime_coprime_primorial n z hp.1 hzn)
        (prime_coprime_primorial (n+k) z hp.2 hznk)
    rw [if_pos hcop]
    simp [hp]
  · split_ifs <;> norm_num

/-- A positive odd displacement can occur for at most one prime pair. -/
theorem odd_shift_prime_count_le_one (A B k : ℕ) (hk : Odd k) :
    ({n ∈ Finset.Ico A B | n.Prime ∧ (n + k).Prime}.card) ≤ 1 := by
  have hsub : {n ∈ Finset.Ico A B | n.Prime ∧ (n + k).Prime} ⊆ {2} := by
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2.1
    have hq := (Finset.mem_filter.mp hn).2.2
    have hodd := hk
    rcases hodd with ⟨a, ha⟩
    rcases hp.eq_two_or_odd with hp2 | hpodd
    · simpa using hp2
    · rcases hq.eq_two_or_odd with hq2 | hqodd
      · have hh := hp.two_le
        have hkn : 0 < k := by omega
        omega
      · omega
  simpa using Finset.card_le_card hsub

/-- Translate a negative shift to a positive shift on a translated interval. -/
theorem negative_shift_card (A B k : ℕ) :
    ({n ∈ Finset.Ico A B | n.Prime ∧ (n - k).Prime}.card) =
      ({n ∈ Finset.Ico (A-k) (B-k) | n.Prime ∧ (n + k).Prime}.card) := by
  apply Finset.card_bij (fun n _ => n-k)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    rcases hn with ⟨⟨hna, hnb⟩, hp, hq⟩
    have hnk : k ≤ n := by have hpos := hq.pos; omega
    refine ⟨⟨?_, ?_⟩, hq, ?_⟩
    · omega
    · omega
    · simpa [Nat.sub_add_cancel hnk] using hp
  · intro x hx y hy hxy
    have hxpos := (Finset.mem_filter.mp hx).2.2.pos
    have hypos := (Finset.mem_filter.mp hy).2.2.pos
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hna, hnb⟩, hp, hq⟩
    refine ⟨n+k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, hq, ?_⟩
    · omega
    · omega
    · simpa using hp

/-- The even negative-shift sieve bound when the translated block is above the cutoff. -/
theorem negative_even_shift_bound (A B k z z₀ : ℕ) (hk : Even k)
    (hab : A ≤ B) (hzA : z < A - k) (hz₀ : 1 ≤ z₀) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
      ((B - k - (A - k) : ℕ) : ℝ) /
        selbergDenom (pairBoundingSieve (A-k) (B-k) k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  rw [negative_shift_card A B k]
  exact pairPrime_count_bound (A-k) (B-k) k z z₀ hk (by omega) hzA hz₀

/-- A negative odd shift has at most one pair after translation. -/
theorem negative_odd_shift_bound (A B k : ℕ) (hk : Odd k) :
    ({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card) ≤ 1 := by
  rw [negative_shift_card A B k]
  exact odd_shift_prime_count_le_one (A-k) (B-k) k hk

/-- The positive-shift bound with at most `z + 1` small-prime exceptions. -/
theorem pairPrime_count_bound_exceptions (A B k z z₀ : ℕ) (hk : Even k)
    (hab : A ≤ B) (hz₀ : 1 ≤ z₀) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n + k).Prime}.card : ℕ) : ℝ) ≤
      ((B - A : ℕ) : ℝ) / selbergDenom (pairBoundingSieve A B k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  have hex : ({n ∈ Finset.Ico A B | n ≤ z}.card : ℝ) ≤ (z + 1 : ℕ) := by
    have hsub : {n ∈ Finset.Ico A B | n ≤ z} ⊆ Finset.range (z+1) := by
      intro n hn
      have hnz := (Finset.mem_filter.mp hn).2
      exact Finset.mem_range.mpr (by omega)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (z+1))
  have hsieve := pairSieveBound_with_remainder A B k z z₀ hk hab hz₀
  have hpoint : ∀ n ∈ Finset.Ico A B,
      (if n.Prime ∧ (n+k).Prime then (1 : ℝ) else 0) ≤
      (if (primorial z).Coprime (n * (n+k)) then 1 else 0) +
        (if n ≤ z then 1 else 0) := by
    intro n hn
    by_cases hp : n.Prime ∧ (n+k).Prime
    · by_cases hnz : n ≤ z
      · simp [hp, hnz]
        split_ifs <;> norm_num
      · have hzn : z < n := by omega
        have hznk : z < n+k := lt_of_lt_of_le hzn (Nat.le_add_right n k)
        have hcop := Nat.Coprime.mul_right (prime_coprime_primorial n z hp.1 hzn)
          (prime_coprime_primorial (n+k) z hp.2 hznk)
        simp [hp, hnz]
        rw [if_pos hcop]
    · simp [hp]
      split_ifs <;> norm_num
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hs
  have heq : (∑ n ∈ Finset.Ico A B, if n ≤ z then (1 : ℝ) else 0) =
      ({n ∈ Finset.Ico A B | n ≤ z}.card : ℝ) := by simp
  have hp_eq : (∑ n ∈ Finset.Ico A B, if n.Prime ∧ (n+k).Prime then (1 : ℝ) else 0) =
      ({n ∈ Finset.Ico A B | n.Prime ∧ (n+k).Prime}.card : ℝ) := by simp
  rw [hp_eq, heq] at hs
  linarith

/-- The negative even-shift bound with small-prime exceptions included. -/
theorem negative_even_shift_bound_exceptions (A B k z z₀ : ℕ) (hk : Even k)
    (hab : A ≤ B) (hz₀ : 1 ≤ z₀) :
    (({n ∈ Finset.Ico A B | n.Prime ∧ (n-k).Prime}.card : ℕ) : ℝ) ≤
      ((B - k - (A - k) : ℕ) : ℝ) /
        selbergDenom (pairBoundingSieve (A-k) (B-k) k z hk) z₀ +
        ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 + (z + 1 : ℕ) := by
  rw [negative_shift_card A B k]
  exact pairPrime_count_bound_exceptions (A-k) (B-k) k z z₀ hk (by omega) hz₀

end PrimeShifts
