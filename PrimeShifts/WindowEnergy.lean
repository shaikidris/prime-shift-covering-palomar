module
public import PrimeShifts.WeightedWindows
public import PrimeShifts.IntervalResidueBuckets
@[expose] public section

/-! Cauchy–Schwarz for the paper's moving integer windows. -/

namespace PrimeShifts
open Finset

/-- An incidence `(p,i)` records the point `p`, the position `p+i` in its
moving window, and the residue class of `p`. -/
def movingWindowBucket (w : ℕ) (z : ℤ × ℕ) : ℤ × ℤ :=
  (z.1 + (z.2 : ℤ), z.1 % (w : ℤ))

/-- Ordered pairs of incidences sharing both the window position and residue. -/
def movingWindowCollisions (A : Finset ℤ) (d w : ℕ) : Finset ((ℤ × ℕ) × (ℤ × ℕ)) :=
  (((A.product (range d)).product (A.product (range d))).filter
    (fun z => movingWindowBucket w z.1 = movingWindowBucket w z.2))

/-- Every occupied position–residue bucket is contained in the common
window support and the set of occupied residues. -/
theorem moving_window_bucket_card_le (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hA : ∀ p ∈ A, a ≤ p ∧ p < b) :
    ((A.product (range d)).image (movingWindowBucket w)).card ≤
      (Ico a (b + (d : ℤ))).card * (A.image (fun p => p % (w : ℤ))).card := by
  have hsub : (A.product (range d)).image (movingWindowBucket w) ⊆
      (Ico a (b + (d : ℤ))).product (A.image (fun p => p % (w : ℤ))) := by
    intro z hz
    obtain ⟨⟨p, i⟩, hpi, rfl⟩ := mem_image.mp hz
    obtain ⟨hp, hi⟩ := mem_product.mp hpi
    obtain ⟨hpa, hpb⟩ := hA p hp
    have hi' : (i : ℤ) < d := by exact_mod_cast (mem_range.mp hi)
    have hi0 : (0 : ℤ) ≤ i := by positivity
    apply mem_product.mpr
    exact ⟨mem_Ico.mpr ⟨by dsimp [movingWindowBucket]; omega,
      by dsimp [movingWindowBucket]; omega⟩, mem_image_of_mem _ hp⟩
  have h := card_le_card hsub
  simpa only [Finset.product_eq_sprod, card_product] using h

/-- Cauchy–Schwarz gives the exact `(d * |A|)^2` lower bound, with the
number of reduced residue classes bounded by `φ(w)`. -/
theorem moving_window_collision_lower (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.card * d) ^ 2 ≤ (Ico a (b + (d : ℤ))).card * w.totient *
      (movingWindowCollisions A d w).card := by
  have hbucket := moving_window_bucket_card_le A a b d w hA
  have hres := occupied_reduced_residue_card_le A w hw hred
  have hbound : ((A.product (range d)).image (movingWindowBucket w)).card ≤
      (Ico a (b + (d : ℤ))).card * w.totient :=
    hbucket.trans (Nat.mul_le_mul_left _ hres)
  have h := same_bucket_pairs_lower (A.product (range d)) (movingWindowBucket w)
  simp only [Finset.product_eq_sprod, card_product, card_range] at h
  exact h.trans (Nat.mul_le_mul_right _ hbound)

/-- The integer window support has precisely the manuscript's length plus
the window width, when the source interval is nonempty. -/
theorem moving_window_support_card (a b : ℤ) (d : ℕ) (hab : a ≤ b) :
    ((Ico a (b + (d : ℤ))).card : ℤ) = b - a + d := by
  rw [Int.card_Ico_of_le (a := a) (b := b + d) (by omega)]
  ring

/-- For a fixed ordered pair in one residue class, collision incidences are
in bijection with positions shared by their two moving windows. -/
theorem moving_window_pair_fiber_card (A : Finset ℤ) (d w : ℕ) (p q : ℤ)
    (hp : p ∈ A) (hq : q ∈ A) (hmod : p % (w : ℤ) = q % (w : ℤ)) :
    ((movingWindowCollisions A d w).filter (fun z => z.1.1 = p ∧ z.2.1 = q)).card =
      (Ico p (p + d) ∩ Ico q (q + d)).card := by
  apply card_bij (fun z _ => z.1.1 + (z.1.2 : ℤ))
  · rintro ⟨⟨p', i⟩, ⟨q', j⟩⟩ hz
    simp only [mem_filter, movingWindowCollisions, Finset.product_eq_sprod, mem_product, mem_range,
      movingWindowBucket, Prod.mk.injEq] at hz
    rcases hz with ⟨⟨⟨⟨hp', hi⟩, hq', hj⟩, heq, hres⟩, rfl, rfl⟩
    simp only [mem_inter, mem_Ico]
    have hi' : (i : ℤ) < d := by exact_mod_cast hi
    have hj' : (j : ℤ) < d := by exact_mod_cast hj
    have hi0 : (0 : ℤ) ≤ i := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    omega
  · rintro ⟨⟨p₁, i₁⟩, ⟨q₁, j₁⟩⟩ h₁ ⟨⟨p₂, i₂⟩, ⟨q₂, j₂⟩⟩ h₂ heq
    simp only [mem_filter, movingWindowCollisions, Finset.product_eq_sprod, mem_product, mem_range,
      movingWindowBucket, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨⟨⟨_, _⟩, _, _⟩, heq₁, _⟩, rfl, rfl⟩
    rcases h₂ with ⟨⟨⟨⟨_, _⟩, _, _⟩, heq₂, _⟩, rfl, rfl⟩
    simp only at heq
    have hi : i₁ = i₂ := by omega
    have hj : j₁ = j₂ := by omega
    subst i₂
    subst j₂
    rfl
  · intro t ht
    simp only [mem_inter, mem_Ico] at ht
    let i := (t - p).toNat
    let j := (t - q).toNat
    have hi : (i : ℤ) = t - p := Int.toNat_of_nonneg (by omega)
    have hj : (j : ℤ) = t - q := Int.toNat_of_nonneg (by omega)
    have hiD : i < d := by exact_mod_cast (show (i : ℤ) < d by omega)
    have hjD : j < d := by exact_mod_cast (show (j : ℤ) < d by omega)
    refine ⟨((p, i), (q, j)), ?_, by simp only; omega⟩
    simp only [mem_filter, movingWindowCollisions, Finset.product_eq_sprod, mem_product, mem_range,
      movingWindowBucket, Prod.mk.injEq, and_true]
    exact ⟨⟨⟨hp, hiD⟩, hq, hjD⟩, by omega, hmod⟩

/-- Expanding the collision count by its ordered source pair gives exactly
the sum of window overlaps within each residue class. -/
theorem moving_window_collisions_eq_pair_overlaps (A : Finset ℤ) (d w : ℕ) :
    (movingWindowCollisions A d w).card =
      ∑ p ∈ A, ∑ q ∈ A, if p % (w : ℤ) = q % (w : ℤ) then
        (Ico p (p + d) ∩ Ico q (q + d)).card else 0 := by
  classical
  have hmap : ∀ z ∈ movingWindowCollisions A d w, (z.1.1, z.2.1) ∈ A.product A := by
    intro z hz
    simp only [movingWindowCollisions, mem_filter, Finset.product_eq_sprod, mem_product,
      mem_range] at hz
    exact mem_product.mpr ⟨hz.1.1.1, hz.1.2.1⟩
  have hfiber := card_eq_sum_card_fiberwise hmap
  change (movingWindowCollisions A d w).card = ∑ pq ∈ A.product A,
    ((movingWindowCollisions A d w).filter (fun z => (z.1.1, z.2.1) = pq)).card at hfiber
  rw [hfiber]
  simp only [Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Prod.mk.injEq]
  by_cases hmod : p % (w : ℤ) = q % (w : ℤ)
  · simp only [hmod, ↓reduceIte]
    exact moving_window_pair_fiber_card A d w p q hp hq hmod
  · simp only [hmod, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    simp only [mem_filter, movingWindowCollisions, Finset.product_eq_sprod, mem_product,
      mem_range, movingWindowBucket, Prod.mk.injEq] at hz
    exact hmod (by simpa [hz.2.1, hz.2.2] using hz.1.2.2)

/-- The concrete residue-class moving-window energy inequality, before
regrouping its pair overlaps by their positive displacement. -/
theorem moving_window_pair_energy_lower (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.card * d) ^ 2 ≤ (Ico a (b + (d : ℤ))).card * w.totient *
      (∑ p ∈ A, ∑ q ∈ A, if p % (w : ℤ) = q % (w : ℤ) then
        (Ico p (p + d) ∩ Ico q (q + d)).card else 0) := by
  simpa only [moving_window_collisions_eq_pair_overlaps] using
    moving_window_collision_lower A a b d w hw hA hred

end PrimeShifts
