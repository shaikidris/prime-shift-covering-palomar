module
public import PrimeShifts.IntervalResidueBuckets
@[expose] public section

/-! Assemble the finite one-shift estimate with the greedy cover. -/

namespace PrimeShifts
open Finset

/-- A quantitative finite prime-covering theorem. If the displayed pair-count
inequality forces at least `gain` new sources whenever more than `threshold`
remain, a budget of `n` shifts covers all but `threshold` block primes. -/
theorem finite_prime_cover_from_buckets (X Y D : ℝ) (a b d : ℤ) (w : ℕ)
    (threshold gain n : ℕ) (hw : 0 < w) (hwd : (w : ℤ) < d)
    (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hbudget : (primesInBlock X Y).card < n * gain)
    (hcriterion : (b/d-a/d+1) * (w.totient : ℤ) *
      (((primesInBlock X Y).card : ℤ) + (2*(d/w)+1) * ((gain : ℤ)-1)) <
        ((threshold : ℤ)+1)^2) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ H.card ≤ n ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold := by
  classical
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by omega
  have hq : 0 ≤ b/d-a/d+1 := by
    have hh := Int.ediv_le_ediv hd hab
    omega
  have hB : 0 ≤ (b/d-a/d+1) * (w.totient : ℤ) := mul_nonneg hq (by positivity)
  have hT : 0 ≤ 2*(d/w)+1 := by
    have hh := Int.ediv_nonneg hd.le hwz.le
    omega
  apply prime_greedy_reaches_threshold X Y D (intervalResidueShifts d w)
    threshold gain n (intervalResidueShifts_admissible d w D hD) ?_ hbudget
  intro A hA hbig
  have hprimeA : ∀ p ∈ A, p.Prime := by
    intro p hp
    exact (mem_filter.mp (hA hp)).2
  have hlargeA : ∀ p ∈ A, w < p := fun p hp => hlarge p (hA hp)
  have hintervalA : ∀ p ∈ A, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b :=
    fun p hp => hinterval p (hA hp)
  obtain ⟨h, hh, hbound⟩ := prime_interval_residue_coverage_bound A X Y a b d w
    hw hwd hab hA hprimeA hlargeA hintervalA
  refine ⟨h, hh, ?_⟩
  by_contra hgain
  have hg : ((A ∩ coveredPrimesInBlock X Y {h}).card : ℤ) ≤ (gain : ℤ) - 1 := by
    have hn : (A ∩ coveredPrimesInBlock X Y {h}).card < gain := Nat.lt_of_not_ge hgain
    have hn' : ((A ∩ coveredPrimesInBlock X Y {h}).card : ℤ) < (gain : ℤ) := by exact_mod_cast hn
    omega
  have hAle : (A.card : ℤ) ≤ ((primesInBlock X Y).card : ℤ) := by
    exact_mod_cast card_le_card hA
  have hbig' : (threshold : ℤ) + 1 ≤ (A.card : ℤ) := by exact_mod_cast hbig
  have hinner : (A.card : ℤ) + (2*(d/w)+1) *
      ((A ∩ coveredPrimesInBlock X Y {h}).card : ℤ) ≤
      ((primesInBlock X Y).card : ℤ) + (2*(d/w)+1) * ((gain : ℤ)-1) := by
    have hh := mul_le_mul_of_nonneg_left hg hT
    linarith
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left hinner hB)
  have hsq : ((threshold : ℤ)+1)^2 ≤ (A.card : ℤ)^2 := by nlinarith
  omega

/-- A bound on the uncovered primes gives the requested coverage fraction. -/
theorem coverage_fraction_of_remainder (X Y c : ℝ) (H : Finset ℤ)
    (threshold : ℕ)
    (hrem : (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ)) :
    c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) := by
  classical
  have hsub : coveredPrimesInBlock X Y H ⊆ primesInBlock X Y := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hsplit := card_sdiff_add_card_inter (primesInBlock X Y) (coveredPrimesInBlock X Y H)
  rw [Finset.inter_eq_right.mpr hsub] at hsplit
  have hsplit' : ((primesInBlock X Y \ coveredPrimesInBlock X Y H).card : ℝ) +
      ((coveredPrimesInBlock X Y H).card : ℝ) = ((primesInBlock X Y).card : ℝ) := by
    exact_mod_cast hsplit
  have hrem' : ((primesInBlock X Y \ coveredPrimesInBlock X Y H).card : ℝ) ≤ threshold := by
    exact_mod_cast hrem
  linarith

/-- The finite bucket criterion yields an admissible list covering any
specified fraction supported by the remainder threshold. -/
theorem finite_prime_fraction_cover_from_buckets (X Y D c : ℝ) (a b d : ℤ) (w : ℕ)
    (threshold gain n : ℕ) (hw : 0 < w) (hwd : (w : ℤ) < d)
    (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hbudget : (primesInBlock X Y).card < n * gain)
    (hcriterion : (b/d-a/d+1) * (w.totient : ℤ) *
      (((primesInBlock X Y).card : ℤ) + (2*(d/w)+1) * ((gain : ℤ)-1)) <
        ((threshold : ℤ)+1)^2)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ)) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ H.card ≤ n ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) := by
  obtain ⟨H, hH, hn, hrem⟩ := finite_prime_cover_from_buckets X Y D a b d w
    threshold gain n hw hwd hD hab hlarge hinterval hbudget hcriterion
  exact ⟨H, hH, hn, coverage_fraction_of_remainder X Y c H threshold hrem hfrac⟩

end PrimeShifts
