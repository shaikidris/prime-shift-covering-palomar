module
public import PrimeShifts.WindowShiftGrouping
@[expose] public section

/-! Real-valued interface for the exact integer window-energy estimate. -/

namespace PrimeShifts
open Finset

/-- Each multiplier in the nonzero-weight range is strictly shorter than
the window. -/
theorem window_multiplier_lt (d w j : ℕ) (hw : 0 < w)
    (hj : j ∈ range ((d - 1) / w)) : (j + 1) * w < d := by
  have hjle : j + 1 ≤ (d - 1) / w := Nat.succ_le_of_lt (mem_range.mp hj)
  have hmul := (Nat.mul_le_mul_right w hjle).trans (Nat.div_mul_le_self (d - 1) w)
  have hpos : 0 < (j + 1) * w := Nat.mul_pos (by omega) hw
  omega

/-- On the multiplier range, the integer truncated weight agrees exactly
with the real triangular weight. -/
theorem window_weight_cast (d w j : ℕ) (hw : 0 < w)
    (hj : j ∈ range ((d - 1) / w)) :
    ((((d : ℤ) - (((j + 1) * w : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
      (d : ℝ) - ((j : ℝ) + 1) * (w : ℝ) := by
  have hlt := window_multiplier_lt d w j hw hj
  have hle : (((j + 1) * w : ℕ) : ℤ) ≤ d := by exact_mod_cast (Nat.le_of_lt hlt)
  have hnonneg : 0 ≤ (d : ℤ) - (((j + 1) * w : ℕ) : ℤ) := sub_nonneg.mpr hle
  have h := Int.toNat_of_nonneg hnonneg
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hc
  exact hc

/-- The moving-window Cauchy–Schwarz inequality, in exactly the real-valued
weighted form consumed by `weighted_window_energy_selects_shift`. -/
theorem moving_window_multiples_energy_real (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (d : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
      ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) *
        ((d : ℝ) * A.card + ∑ j ∈ range ((d - 1) / w),
          2 * ((d : ℝ) - ((j : ℝ) + 1) * w) *
            ((shiftSources A (((j + 1) * w : ℕ) : ℤ)).card : ℝ)) := by
  have hn := moving_window_multiples_energy_lower A a b d w hw hA hred
  have hr : (((A.card * d) ^ 2 : ℕ) : ℝ) ≤
      (((Ico a (b + (d : ℤ))).card * w.totient *
        (A.card * d + 2 * (∑ j ∈ range ((d - 1) / w),
          ((d : ℤ) - (((j + 1) * w : ℕ) : ℤ)).toNat *
            (shiftSources A (((j + 1) * w : ℕ) : ℤ)).card)) : ℕ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hr
  have hsum : (2 : ℝ) * (∑ j ∈ range ((d - 1) / w),
        ((((d : ℤ) - (((j + 1) * w : ℕ) : ℤ)).toNat : ℕ) : ℝ) *
          ((shiftSources A (((j + 1) * w : ℕ) : ℤ)).card : ℝ)) =
      ∑ j ∈ range ((d - 1) / w),
        2 * ((d : ℝ) - ((j : ℝ) + 1) * w) *
          ((shiftSources A (((j + 1) * w : ℕ) : ℤ)).card : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [window_weight_cast d w j hw hj]
    ring
  push_cast at hsum
  rw [hsum] at hr
  push_cast
  nlinarith

/-- For a subset of the population, sources with targets in that subset are
also covered by the same shift in the full population. -/
theorem subset_shift_sources_le (A P : Finset ℤ) (h : ℤ) (hAP : A ⊆ P) :
    (shiftSources A h).card ≤ (A ∩ shiftSources P h).card := by
  apply card_le_card
  intro p hp
  obtain ⟨hpA, htarget⟩ := mem_filter.mp hp
  exact mem_inter.mpr ⟨hpA, mem_filter.mpr ⟨hAP hpA, hAP htarget⟩⟩

/-- The real window energy supplies the greedy theorem for an actual finite
population. Only the diagonal and budget inequalities remain as numerical
hypotheses; no window-energy hypothesis is assumed. -/
theorem moving_window_greedy_from_diagonal (P : Finset ℤ) (a b : ℤ)
    (d w threshold n : ℕ) (κ : ℝ)
    (hP : 0 < P.card) (ht : 0 < threshold) (hw : 0 < w) (hwd : w < d)
    (hPbounds : ∀ p ∈ P, a ≤ p ∧ p < b)
    (hPred : ∀ p ∈ P, w.Coprime ((p % (w : ℤ)).toNat))
    (hdiagonal : ∀ A : Finset ℤ, A ⊆ P → threshold < A.card →
      (((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ)) *
        ((d : ℝ) * A.card + ((d : ℝ) ^ 2 / w) * (κ * (A.card : ℝ) ^ 2)) ≤
          (d : ℝ) ^ 2 * (A.card : ℝ) ^ 2)
    (hbudget : (P.card : ℝ) / threshold - 1 < (n : ℝ) * ((P.card : ℝ) * κ)) :
    ∃ H : Finset ℤ, H ⊆ forwardWindowShifts d w ∧ H.card ≤ n ∧
      (P \ H.biUnion (shiftSources P)).card ≤ threshold := by
  let m := (d - 1) / w
  let C : ℝ := ((Ico a (b + (d : ℤ))).card : ℝ) * w.totient
  have hm : 0 < m := by
    dsimp [m]
    have hone : 1 ≤ (d - 1) / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
    omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hfitN : m * w ≤ d := by
    dsimp [m]
    exact (Nat.div_mul_le_self (d - 1) w).trans (Nat.sub_le _ _)
  have hfit : (m : ℝ) * w ≤ d := by exact_mod_cast hfitN
  have hC : 0 < C := by
    have hne : P.Nonempty := Finset.card_pos.mp hP
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpa, hpb⟩ := hPbounds p hp
    have hs : (Ico a (b + (d : ℤ))).Nonempty := ⟨p, mem_Ico.mpr ⟨hpa, by omega⟩⟩
    have hspos := Finset.card_pos.mpr hs
    have hphi := Nat.totient_pos.mpr hw
    dsimp [C]
    positivity
  apply weighted_energy_greedy_cover P (forwardWindowShifts d w) (shiftSources P)
    (fun j => (((j + 1) * w : ℕ) : ℤ)) threshold n m d w C κ
    hP ht hm hdR hwR hC hfit ?_ ?_ ?_ hbudget
  · intro j hj
    have hj' : j ∈ range ((d - 1) / w) := by simpa [m] using hj
    have hlt := window_multiplier_lt d w j hw hj'
    have hpos : 0 < (j + 1) * w := Nat.mul_pos (by omega) hw
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨by exact_mod_cast hpos, by exact_mod_cast hlt⟩,
      ⟨(j + 1 : ℕ), by push_cast; ring⟩⟩
  · intro A hAP hlarge
    have henergy := moving_window_multiples_energy_real A a b d w hw
      (fun p hp => hPbounds p (hAP hp)) (fun p hp => hPred p (hAP hp))
    have hsum : (∑ j ∈ range m, 2 * ((d : ℝ) - ((j : ℝ) + 1) * w) *
        ((shiftSources A (((j + 1) * w : ℕ) : ℤ)).card : ℝ)) ≤
      ∑ j ∈ range m, 2 * ((d : ℝ) - ((j : ℝ) + 1) * w) *
        ((A ∩ shiftSources P (((j + 1) * w : ℕ) : ℤ)).card : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ∈ range ((d - 1) / w) := by simpa [m] using hj
      have hlt := window_multiplier_lt d w j hw hj'
      have hltR : (((j + 1) * w : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt hlt)
      have hcoeff : 0 ≤ 2 * ((d : ℝ) - ((j : ℝ) + 1) * w) := by push_cast at hltR; linarith
      have hcard := subset_shift_sources_le A P (((j + 1) * w : ℕ) : ℤ) hAP
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hcoeff
    dsimp [m, C] at *
    nlinarith [mul_nonneg (le_of_lt hC) (sub_nonneg.mpr hsum)]
  · simpa [C] using hdiagonal

/-- If the diagonal is at most an `ε` fraction at the stopping threshold,
then the sharp quadratic gain coefficient `(1-ε)w/C` works throughout. -/
theorem window_diagonal_relative_error (C d w ε t b : ℝ)
    (hC : 0 < C) (hd : 0 < d) (hw : 0 < w) (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (htb : t ≤ b) (hsmall : C ≤ ε * d * t) :
    C * (d * b + (d ^ 2 / w) * (((1 - ε) * w / C) * b ^ 2)) ≤
      d ^ 2 * b ^ 2 := by
  have hb : 0 ≤ b := ht.trans htb
  have hbound : C ≤ ε * d * b := by
    have h := mul_le_mul_of_nonneg_left htb (mul_nonneg hε (le_of_lt hd))
    nlinarith
  have hdiag : C * d * b ≤ ε * d ^ 2 * b ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hbound (mul_nonneg (le_of_lt hd) hb)
    nlinarith
  have hcancel : C * ((d ^ 2 / w) * (((1 - ε) * w / C) * b ^ 2)) =
      (1 - ε) * d ^ 2 * b ^ 2 := by
    field_simp
  nlinarith

/-- A finite moving-window cover with the paper's explicit relative-error
gain. Its remaining hypotheses are concrete scale and budget inequalities. -/
theorem moving_window_greedy_relative_error (P : Finset ℤ) (a b : ℤ)
    (d w threshold n : ℕ) (ε : ℝ)
    (hP : 0 < P.card) (ht : 0 < threshold) (hw : 0 < w) (hwd : w < d)
    (hε : 0 ≤ ε)
    (hPbounds : ∀ p ∈ P, a ≤ p ∧ p < b)
    (hPred : ∀ p ∈ P, w.Coprime ((p % (w : ℤ)).toNat))
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold)
    (hbudget : (P.card : ℝ) / threshold - 1 <
      (n : ℝ) * ((P.card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)))) :
    ∃ H : Finset ℤ, H ⊆ forwardWindowShifts d w ∧ H.card ≤ n ∧
      (P \ H.biUnion (shiftSources P)).card ≤ threshold := by
  let C : ℝ := ((Ico a (b + (d : ℤ))).card : ℝ) * w.totient
  have hC : 0 < C := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
    obtain ⟨hpa, hpb⟩ := hPbounds p hp
    have hs : (Ico a (b + (d : ℤ))).Nonempty := ⟨p, mem_Ico.mpr ⟨hpa, by omega⟩⟩
    have hspos := Finset.card_pos.mpr hs
    have hphi := Nat.totient_pos.mpr hw
    dsimp [C]
    positivity
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  apply moving_window_greedy_from_diagonal P a b d w threshold n ((1 - ε) * w / C)
    hP ht hw hwd hPbounds hPred ?_ (by simpa [C] using hbudget)
  intro A hAP hlarge
  have htR : (0 : ℝ) ≤ threshold := by positivity
  have htb : (threshold : ℝ) ≤ A.card := by exact_mod_cast (Nat.le_of_lt hlarge)
  exact window_diagonal_relative_error C d w ε threshold A.card hC hd hwR hε htR htb hsmall

/-- Remaining prime sources inject into the remaining integer sources of
the same shift list. -/
theorem uncovered_prime_image_subset (P : Finset ℕ) (X Y : ℝ) (H : Finset ℤ)
    (hP : P ⊆ primesInBlock X Y) :
    (P \ coveredPrimesInBlock X Y H).image (fun p : ℕ => (p : ℤ)) ⊆
      (P.image (fun p : ℕ => (p : ℤ))) \ H.biUnion (shiftSources (P.image (fun p : ℕ => (p : ℤ)))) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨hpP, hpnot⟩ := mem_sdiff.mp hp
  apply mem_sdiff.mpr
  refine ⟨mem_image_of_mem _ hpP, ?_⟩
  intro hcovered
  obtain ⟨h, hhH, hhsource⟩ := mem_biUnion.mp hcovered
  obtain ⟨_, htarget⟩ := mem_filter.mp hhsource
  obtain ⟨q, hqP, hqeq⟩ := mem_image.mp htarget
  apply hpnot
  apply mem_filter.mpr
  exact ⟨hP hpP, h, hhH, q, hP hqP, hqeq.symm⟩

/-- Transfer the integer moving-window construction to the paper's
in-block prime-coverage relation. -/
theorem prime_moving_window_greedy_relative_error (X Y D : ℝ) (a b : ℤ)
    (d w threshold n : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε)
    (hJ : AdmissibleShifts D (forwardWindowShifts d w))
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hPred : ∀ p ∈ primesInBlock X Y, w.Coprime (((p : ℤ) % (w : ℤ)).toNat))
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold)
    (hbudget : ((primesInBlock X Y).card : ℝ) / threshold - 1 <
      (n : ℝ) * (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)))) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ H.card ≤ n ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold := by
  let P := primesInBlock X Y
  let Pz := P.image (fun p : ℕ => (p : ℤ))
  have hcard : Pz.card = P.card := by
    dsimp [Pz]
    exact card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)
  have hPz : 0 < Pz.card := by simpa [hcard, P] using hP
  have hbounds : ∀ p ∈ Pz, a ≤ p ∧ p < b := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hPbounds q hq
  have hred : ∀ p ∈ Pz, w.Coprime ((p % (w : ℤ)).toNat) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hPred q hq
  have hbudgetz : (Pz.card : ℝ) / threshold - 1 <
      (n : ℝ) * ((Pz.card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient))) := by
    simpa [hcard, P] using hbudget
  obtain ⟨H, hHJ, hcardH, hremain⟩ := moving_window_greedy_relative_error
    Pz a b d w threshold n ε hPz ht hw hwd hε hbounds hred hsmall hbudgetz
  refine ⟨H, fun h hh => hJ h (hHJ hh), hcardH, ?_⟩
  have hsub := uncovered_prime_image_subset P X Y H (by intro p hp; exact hp)
  have hle := card_le_card hsub
  have himage : ((P \ coveredPrimesInBlock X Y H).image (fun p : ℕ => (p : ℤ))).card =
      (P \ coveredPrimesInBlock X Y H).card :=
    card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)
  rw [himage] at hle
  exact hle.trans hremain

/-- Positive window shifts are admissible as soon as the allowed radius is
at least the window width. -/
theorem forward_window_shifts_admissible (d w : ℕ) (D : ℝ) (hD : (d : ℝ) ≤ D) :
    AdmissibleShifts D (forwardWindowShifts d w) := by
  intro h hh
  obtain ⟨hrange, _⟩ := mem_filter.mp hh
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hrange
  have hposR : (0 : ℝ) ≤ h := by exact_mod_cast (show (0 : ℤ) ≤ h by omega)
  have hleR : (h : ℝ) ≤ d := by exact_mod_cast (show h ≤ (d : ℤ) by omega)
  exact ⟨by omega, (abs_of_nonneg hposR).trans_le (hleR.trans hD)⟩

/-- Prime sources larger than the modulus satisfy the reduced-residue
condition needed by the moving-window construction. -/
theorem block_primes_reduced_above_modulus (X Y : ℝ) (w : ℕ) (hw : 0 < w)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p) :
    ∀ p ∈ primesInBlock X Y, w.Coprime (((p : ℤ) % (w : ℤ)).toNat) := by
  intro p hp
  have hprime : p.Prime := (mem_filter.mp hp).2
  exact prime_residue_reduced p w hprime hw (hlarge p hp)

end PrimeShifts
