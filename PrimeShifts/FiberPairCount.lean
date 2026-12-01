module
public import PrimeShifts.FiniteGreedyCover
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section

/-! Finite collision counts for the one-shift gain. -/

namespace PrimeShifts
open Finset

/-- Squared fiber sizes count ordered pairs with the same bucket. -/
theorem same_bucket_pairs_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (bucket : α → β) :
    ((A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)).card =
      ∑ b ∈ A.image bucket, (A.filter (fun x => bucket x = b)).card ^ 2 := by
  classical
  let S := (A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)
  have hmaps : ∀ z ∈ S, bucket z.1 ∈ A.image bucket := by
    intro z hz
    have hz' := (mem_filter.mp hz).1
    exact mem_image.mpr ⟨z.1, (mem_product.mp hz').1, rfl⟩
  have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
  change S.card = ∑ b ∈ A.image bucket,
    (S.filter (fun z => bucket z.1 = b)).card at hfiber
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro b hb
  have heq : S.filter (fun z => bucket z.1 = b) =
      (A.filter (fun x => bucket x = b)).product (A.filter (fun x => bucket x = b)) := by
    ext z
    simp only [S, Finset.product_eq_sprod, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hb⟩
      exact ⟨⟨h1, hb⟩, h2, heq.symm.trans hb⟩
    · rintro ⟨⟨h1, hb1⟩, h2, hb2⟩
      exact ⟨⟨⟨h1, h2⟩, hb1.trans hb2.symm⟩, hb1⟩
  rw [heq, Finset.product_eq_sprod, Finset.card_product, pow_two]

/-- Cauchy–Schwarz forces many same-bucket ordered pairs. -/
theorem same_bucket_pairs_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (bucket : α → β) :
    A.card ^ 2 ≤ (A.image bucket).card *
      ((A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)).card := by
  classical
  rw [same_bucket_pairs_card]
  have h := sq_sum_le_card_mul_sum_sq (s := A.image bucket)
    (f := fun b => (A.filter (fun x => bucket x = b)).card)
  rw [← Finset.card_eq_sum_card_image bucket A] at h
  exact h

/-- If non-diagonal collisions are accounted for by candidate shifts, one
candidate has at least the average collision count. The hypothesis `hcount`
is the arithmetic pair-to-shift obligation for the intended buckets. -/
theorem exists_frequent_shift_of_pair_count
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (bucket : α → β) (J : Finset γ) (gain : γ → ℕ)
    (hJ : J.Nonempty)
    (hcount : ((A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)).card ≤
      A.card + ∑ h ∈ J, gain h) :
    ∃ h ∈ J, A.card ^ 2 ≤ (A.image bucket).card * (A.card + J.card * gain h) := by
  obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image J gain hJ
  refine ⟨h, hh, ?_⟩
  have hsum : (∑ j ∈ J, gain j) ≤ J.card * gain h := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul J gain (gain h) hmax
  have hlower := same_bucket_pairs_lower A bucket
  have hupper : ((A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)).card ≤
      A.card + J.card * gain h := by omega
  exact hlower.trans (Nat.mul_le_mul_left _ hupper)

/-- Sources whose translate by `h` is also in `A`. -/
def shiftSources (A : Finset ℤ) (h : ℤ) : Finset ℤ :=
  A.filter (fun p => p + h ∈ A)

/-- Every non-diagonal same-bucket pair is charged to its difference. -/
theorem same_bucket_pairs_le_shift_sources
    {β : Type*} [DecidableEq β] (A J : Finset ℤ) (bucket : ℤ → β)
    (hJ : ∀ p ∈ A, ∀ q ∈ A, bucket p = bucket q → p ≠ q → q - p ∈ J) :
    ((A.product A).filter (fun pq => bucket pq.1 = bucket pq.2)).card ≤
      A.card + ∑ h ∈ J, (shiftSources A h).card := by
  classical
  let diag : Finset (ℤ × ℤ) := A.image (fun p => (p, p))
  let pairs : ℤ → Finset (ℤ × ℤ) := fun h =>
    (shiftSources A h).image (fun p => (p, p+h))
  have hsub : (A.product A).filter (fun pq => bucket pq.1 = bucket pq.2) ⊆
      diag ∪ J.biUnion pairs := by
    intro z hz
    obtain ⟨⟨hp, hq⟩, heq⟩ := mem_filter.mp hz |>.imp_left (fun h => mem_product.mp h)
    by_cases hpq : z.1 = z.2
    · apply mem_union_left
      apply mem_image.mpr
      exact ⟨z.1, hp, Prod.ext rfl hpq⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨z.2-z.1, hJ z.1 hp z.2 hq heq hpq, ?_⟩
      apply mem_image.mpr
      refine ⟨z.1, ?_, ?_⟩
      · apply mem_filter.mpr
        exact ⟨hp, by simpa [shiftSources] using hq⟩
      · cases z
        simp
  have hdiag : diag.card = A.card := by
    apply card_image_of_injective
    intro x y h
    exact congrArg Prod.fst h
  have hpairs : ∀ h, (pairs h).card = (shiftSources A h).card := by
    intro h
    apply card_image_of_injective
    intro x y heq
    exact congrArg Prod.fst heq
  calc
    _ ≤ (diag ∪ J.biUnion pairs).card := card_le_card hsub
    _ ≤ diag.card + (J.biUnion pairs).card := card_union_le _ _
    _ ≤ A.card + ∑ h ∈ J, (pairs h).card := by rw [hdiag]; gcongr; exact card_biUnion_le
    _ = _ := by simp only [hpairs]

/-- A nonempty candidate set containing every nonzero within-bucket
difference contains a shift with the displayed quantitative gain. -/
theorem exists_frequent_shift_from_buckets
    {β : Type*} [DecidableEq β] (A J : Finset ℤ) (bucket : ℤ → β)
    (hne : J.Nonempty)
    (hJ : ∀ p ∈ A, ∀ q ∈ A, bucket p = bucket q → p ≠ q → q - p ∈ J) :
    ∃ h ∈ J, A.card ^ 2 ≤ (A.image bucket).card *
      (A.card + J.card * (shiftSources A h).card) := by
  apply exists_frequent_shift_of_pair_count A bucket J (fun h => (shiftSources A h).card) hne
  exact same_bucket_pairs_le_shift_sources A J bucket hJ

end PrimeShifts
