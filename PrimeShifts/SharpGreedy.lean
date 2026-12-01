module
public import PrimeShifts.FiniteGreedyCover
public import Mathlib.Tactic
@[expose] public section

/-! The reciprocal potential used by the sharp partial-cover argument. -/

namespace PrimeShifts

/-- A quadratic gain gives a fixed increment of the reciprocal potential. -/
theorem reciprocal_potential_step (N b g δ : ℝ)
    (hN : 0 ≤ N) (hb : 0 < b) (hg : 0 ≤ g) (hrem : 0 < b - g)
    (hgain : δ * b ^ 2 ≤ N * g) :
    δ ≤ N / (b - g) - N / b := by
  have hmul : 0 < b * (b - g) := mul_pos hb hrem
  have hδ : δ ≤ N * g / b ^ 2 := (le_div_iff₀ (sq_pos_of_pos hb)).2 hgain
  have hcompare : N * g / b ^ 2 ≤ N * g / (b * (b - g)) := by
    apply div_le_div_of_nonneg_left (mul_nonneg hN hg) hmul
    nlinarith
  have hid : N * g / (b * (b - g)) = N / (b - g) - N / b := by
    field_simp
    ring
  linarith

/-- The potential increments telescope along any finite greedy trajectory. -/
theorem reciprocal_potential_telescope (N δ : ℝ) (b : ℕ → ℝ) (n : ℕ)
    (hstart : b 0 = N) (hN : 0 < N)
    (hstep : ∀ i < n, δ ≤ N / b (i + 1) - N / b i) :
    (n : ℝ) * δ ≤ N / b n - 1 := by
  induction n with
  | zero => simp [hstart, ne_of_gt hN]
  | succ n ih =>
      have hi := ih (fun i hi => hstep i (by omega))
      have hs := hstep n (by omega)
      push_cast
      linarith

/-- Quadratic gain at every unfinished stage yields a reciprocal-potential
bound, with the actual finite set of selected shifts retained. -/
theorem finite_quadratic_greedy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (J : Finset β) (cover : β → Finset α)
    (threshold : ℕ) (κ : ℝ) (hP : 0 < P.card)
    (hstep : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      ∃ h ∈ J, κ * (A.card : ℝ) ^ 2 ≤ ((A ∩ cover h).card : ℝ)) :
    ∀ n : ℕ, ∃ H : Finset β, H ⊆ J ∧ H.card ≤ n ∧
      ((P \ H.biUnion cover).card ≤ threshold ∨
       (n : ℝ) * ((P.card : ℝ) * κ) ≤
         (P.card : ℝ) / ((P \ H.biUnion cover).card : ℝ) - 1) := by
  intro n
  induction n with
  | zero =>
      refine ⟨∅, Finset.empty_subset _, by simp, Or.inr ?_⟩
      simp [ne_of_gt (show (0 : ℝ) < P.card by exact_mod_cast hP)]
  | succ n ih =>
      obtain ⟨H, hHJ, hcard, hresult⟩ := ih
      by_cases hfinish : (P \ H.biUnion cover).card ≤ threshold
      · exact ⟨H, hHJ, by omega, Or.inl hfinish⟩
      · have hpot := hresult.resolve_left hfinish
        let A := P \ H.biUnion cover
        have hAbig : threshold < A.card := by dsimp [A]; omega
        obtain ⟨h, hhJ, hhgain⟩ := hstep A Finset.sdiff_subset hAbig
        have hnew : P \ (insert h H).biUnion cover = A \ cover h := by
          dsimp [A]
          ext x
          simp only [Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_union]
          tauto
        refine ⟨insert h H, Finset.insert_subset hhJ hHJ,
          (Finset.card_insert_le _ _).trans (by omega), ?_⟩
        rw [hnew]
        by_cases hdone : (A \ cover h).card ≤ threshold
        · exact Or.inl hdone
        · right
          have hApos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
          have hrem : (0 : ℝ) < (A \ cover h).card := by
            exact_mod_cast (show 0 < (A \ cover h).card by omega)
          have hsplit := Finset.card_sdiff_add_card_inter A (cover h)
          have hsplitR : ((A \ cover h).card : ℝ) + ((A ∩ cover h).card : ℝ) = A.card := by
            exact_mod_cast hsplit
          have hgain : ((P.card : ℝ) * κ) * (A.card : ℝ) ^ 2 ≤
              (P.card : ℝ) * ((A ∩ cover h).card : ℝ) := by
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ P.card by positivity) (sub_nonneg.mpr hhgain)]
          have hinc := reciprocal_potential_step (P.card : ℝ) (A.card : ℝ)
            ((A ∩ cover h).card : ℝ) ((P.card : ℝ) * κ)
            (by positivity) hApos (by positivity) (by linarith) hgain
          change (n : ℝ) * ((P.card : ℝ) * κ) ≤ (P.card : ℝ) / (A.card : ℝ) - 1 at hpot
          have hsub : (A.card : ℝ) - ((A ∩ cover h).card : ℝ) =
              ((A \ cover h).card : ℝ) := by linarith
          rw [hsub] at hinc
          push_cast
          linarith

/-- A strict potential budget forces the greedy process to reach the target. -/
theorem finite_quadratic_greedy_reaches_threshold {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (J : Finset β) (cover : β → Finset α)
    (threshold n : ℕ) (κ : ℝ) (hP : 0 < P.card) (ht : 0 < threshold)
    (hstep : ∀ A : Finset α, A ⊆ P → threshold < A.card →
      ∃ h ∈ J, κ * (A.card : ℝ) ^ 2 ≤ ((A ∩ cover h).card : ℝ))
    (hbudget : (P.card : ℝ) / threshold - 1 < (n : ℝ) * ((P.card : ℝ) * κ)) :
    ∃ H : Finset β, H ⊆ J ∧ H.card ≤ n ∧ (P \ H.biUnion cover).card ≤ threshold := by
  obtain ⟨H, hHJ, hcard, hresult⟩ := finite_quadratic_greedy P J cover threshold κ hP hstep n
  refine ⟨H, hHJ, hcard, ?_⟩
  rcases hresult with hdone | hpot
  · exact hdone
  · by_contra hdone
    have htR : (0 : ℝ) < threshold := by exact_mod_cast ht
    have hle : (threshold : ℝ) ≤ (P \ H.biUnion cover).card := by
      exact_mod_cast (show threshold ≤ (P \ H.biUnion cover).card by omega)
    have hquot := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ P.card by positivity) htR hle
    linarith

/-- The quadratic-gain budget constructs a shift list for the paper's
in-block coverage problem. The weighted pair estimate must supply `hstep`. -/
theorem prime_quadratic_greedy_reaches_threshold (X Y D : ℝ) (J : Finset ℤ)
    (threshold n : ℕ) (κ : ℝ)
    (hJ : AdmissibleShifts D J) (hP : 0 < (primesInBlock X Y).card)
    (ht : 0 < threshold)
    (hstep : ∀ A : Finset ℕ, A ⊆ primesInBlock X Y → threshold < A.card →
      ∃ h ∈ J, κ * (A.card : ℝ) ^ 2 ≤
        ((A ∩ coveredPrimesInBlock X Y {h}).card : ℝ))
    (hbudget : ((primesInBlock X Y).card : ℝ) / threshold - 1 <
      (n : ℝ) * (((primesInBlock X Y).card : ℝ) * κ)) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ H.card ≤ n ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold := by
  classical
  obtain ⟨H, hHJ, hcard, hremain⟩ := finite_quadratic_greedy_reaches_threshold
    (primesInBlock X Y) J (fun h => coveredPrimesInBlock X Y {h})
    threshold n κ hP ht hstep hbudget
  refine ⟨H, fun h hh => hJ h (hHJ hh), hcard, ?_⟩
  rwa [inBlockCoverage_eq_biUnion]

end PrimeShifts
