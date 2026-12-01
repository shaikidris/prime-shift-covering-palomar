module
public import PrimeShifts.Coverage
@[expose] public section

/-! A finite greedy covering lemma for the upper-bound proof. -/

namespace PrimeShifts

/-- If every sufficiently large remaining set has a shift covering at least
`gain` elements, then after at most `n` choices either the remaining set is
below `threshold` or at least `n * gain` elements have been removed. -/
theorem finite_greedy_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (J : Finset β) (cover : β → Finset α) (threshold gain : ℕ)
    (hstep : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      ∃ h ∈ J, gain ≤ (A ∩ cover h).card) :
    ∀ n : ℕ, ∃ H : Finset β, H ⊆ J ∧ H.card ≤ n ∧
      ((P \ H.biUnion cover).card ≤ threshold ∨
        (P \ H.biUnion cover).card + n * gain ≤ P.card) := by
  intro n
  induction n with
  | zero =>
      refine ⟨∅, Finset.empty_subset _, by simp, Or.inr ?_⟩
      simp
  | succ n ih =>
      obtain ⟨H, hHJ, hcard, hresult⟩ := ih
      by_cases hfinish : (P \ H.biUnion cover).card ≤ threshold
      · exact ⟨H, hHJ, by omega, Or.inl hfinish⟩
      · have hremaining := hresult.resolve_left hfinish
        let A := P \ H.biUnion cover
        have hA : A ⊆ P := Finset.sdiff_subset
        have hAbig : threshold < A.card := by dsimp [A]; omega
        obtain ⟨h, hhJ, hhgain⟩ := hstep A hA hAbig
        refine ⟨insert h H, Finset.insert_subset hhJ hHJ, ?_, Or.inr ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · have hnew : P \ (insert h H).biUnion cover = A \ cover h := by
            dsimp [A]
            ext x
            simp only [Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_union]
            tauto
          rw [hnew, Nat.succ_mul]
          have hsplit := Finset.card_sdiff_add_card_inter A (cover h)
          dsimp [A] at hsplit hhgain
          dsimp [A]
          omega

/-- A budget whose guaranteed total gain exceeds the population forces the
greedy construction to reach the stopping threshold. -/
theorem finite_greedy_reaches_threshold {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (J : Finset β) (cover : β → Finset α) (threshold gain n : ℕ)
    (hstep : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      ∃ h ∈ J, gain ≤ (A ∩ cover h).card)
    (hbudget : P.card < n * gain) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ n ∧ (P \ H.biUnion cover).card ≤ threshold := by
  obtain ⟨H, hHJ, hcard, h⟩ := finite_greedy_cover P J cover threshold gain hstep n
  refine ⟨H, hHJ, hcard, ?_⟩
  rcases h with hfinish | hbudget'
  · exact hfinish
  · omega

/-- In-block coverage by a shift list is the union of singleton coverage sets. -/
theorem inBlockCoverage_eq_biUnion (X Y : ℝ) (H : Finset ℤ) :
    coveredPrimesInBlock X Y H = H.biUnion (fun h => coveredPrimesInBlock X Y {h}) := by
  classical
  ext p
  simp only [coveredPrimesInBlock, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h, hh, q, hq, heq⟩
    exact ⟨h, hh, hp, h, rfl, q, hq, heq⟩
  · rintro ⟨h, hh, hp, k, hk, q, hq, heq⟩
    subst k
    exact ⟨hp, h, hh, q, hq, heq⟩

/-- Transfer a uniform single-shift gain to an admissible list that covers
all but the prescribed number of the block's prime sources. -/
theorem prime_greedy_reaches_threshold (X Y D : ℝ) (J : Finset ℤ)
    (threshold gain n : ℕ) (hJ : AdmissibleShifts D J)
    (hstep : ∀ A : Finset ℕ, A ⊆ primesInBlock X Y → threshold < A.card →
      ∃ h ∈ J, gain ≤ (A ∩ coveredPrimesInBlock X Y {h}).card)
    (hbudget : (primesInBlock X Y).card < n * gain) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ H.card ≤ n ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold := by
  classical
  obtain ⟨H, hHJ, hcard, hremain⟩ := finite_greedy_reaches_threshold
    (primesInBlock X Y) J (fun h => coveredPrimesInBlock X Y {h}) threshold gain n hstep hbudget
  refine ⟨H, fun h hh => hJ h (hHJ hh), hcard, ?_⟩
  rwa [inBlockCoverage_eq_biUnion]

end PrimeShifts
