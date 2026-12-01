module
public import PrimeShifts.WindowEnergyReal
public import PrimeShifts.FinitePrimeCover
@[expose] public section

/-! Integer budgets for the sharp moving-window construction. -/

namespace PrimeShifts
open Finset

/-- One more than the floor of the real budget is sufficient for the strict
greedy stopping inequality and is at most one above that real budget. -/
theorem sharp_greedy_budget_rounding (N T κ : ℝ)
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N) (hκ : 0 < κ) :
    let B := (N / T - 1) / (N * κ)
    let n := ⌊B⌋₊ + 1
    N / T - 1 < (n : ℝ) * (N * κ) ∧ (n : ℝ) ≤ B + 1 := by
  dsimp
  have hden : 0 < N * κ := mul_pos hN hκ
  have hratio : 1 ≤ N / T := (le_div_iff₀ hT).2 (by simpa using hTN)
  have hB : 0 ≤ (N / T - 1) / (N * κ) := div_nonneg (by linarith) hden.le
  have hlt := Nat.lt_floor_add_one ((N / T - 1) / (N * κ))
  have hle := Nat.floor_le hB
  constructor
  · have h := mul_lt_mul_of_pos_right hlt hden
    have hcancel : (N / T - 1) / (N * κ) * (N * κ) = N / T - 1 := by field_simp
    push_cast
    rw [hcancel] at h
    exact h
  · push_cast
    linarith

/-- A concrete admissible prime-block cover whose size is bounded by the
unrounded reciprocal-potential budget plus one. -/
theorem prime_moving_window_explicit_budget (X Y D : ℝ) (a b : ℤ)
    (d w threshold : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (htP : threshold ≤ (primesInBlock X Y).card)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      (primesInBlock X Y \ coveredPrimesInBlock X Y H).card ≤ threshold ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) / threshold - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  let N : ℝ := (primesInBlock X Y).card
  let C : ℝ := ((Ico a (b + (d : ℤ))).card : ℝ) * w.totient
  let κ : ℝ := (1 - ε) * w / C
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hP
  have hT : (0 : ℝ) < threshold := by exact_mod_cast ht
  have hTN : (threshold : ℝ) ≤ N := by dsimp [N]; exact_mod_cast htP
  have hC : 0 < C := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
    obtain ⟨hpa, hpb⟩ := hPbounds p hp
    have hs : (Ico a (b + (d : ℤ))).Nonempty := ⟨p, mem_Ico.mpr ⟨hpa, by omega⟩⟩
    have hspos := Finset.card_pos.mpr hs
    have hphi := Nat.totient_pos.mpr hw
    dsimp [C]
    positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let B := (N / threshold - 1) / (N * κ)
  let n := ⌊B⌋₊ + 1
  have hround := sharp_greedy_budget_rounding N threshold κ hN hT hTN hκ
  change N / threshold - 1 < (n : ℝ) * (N * κ) ∧ (n : ℝ) ≤ B + 1 at hround
  have hbudget : ((primesInBlock X Y).card : ℝ) / threshold - 1 <
      (n : ℝ) * (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w /
        (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient))) := by
    simpa [N, κ, C] using hround.1
  obtain ⟨H, hH, hHn, hremain⟩ := prime_moving_window_greedy_relative_error
    X Y D a b d w threshold n ε hP ht hw hwd hε
    (forward_window_shifts_admissible d w D hD) hPbounds
    (block_primes_reduced_above_modulus X Y w hw hlarge) hsmall hbudget
  refine ⟨H, hH, hremain, ?_⟩
  have hcast : (H.card : ℝ) ≤ n := by exact_mod_cast hHn
  have hB : B = ((N / threshold - 1) * C) / (N * ((1 - ε) * w)) := by
    dsimp [B, κ]
    field_simp
  dsimp [N, C] at *
  rw [hB] at hround
  exact hcast.trans hround.2

/-- The explicit budget gives the requested covered fraction whenever the
integer stopping threshold leaves at most `(1-c)` of the sources. -/
theorem prime_moving_window_fraction_explicit_budget (X Y D c : ℝ) (a b : ℤ)
    (d w threshold : ℕ) (ε : ℝ)
    (hP : 0 < (primesInBlock X Y).card) (ht : 0 < threshold)
    (htP : threshold ≤ (primesInBlock X Y).card)
    (hw : 0 < w) (hwd : w < d) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (d : ℝ) ≤ D)
    (hPbounds : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) < b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hsmall : ((Ico a (b + (d : ℤ))).card : ℝ) * (w.totient : ℝ) ≤
      ε * d * threshold)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ)) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ (coveredPrimesInBlock X Y H).card ∧
      (H.card : ℝ) ≤
        ((((primesInBlock X Y).card : ℝ) / threshold - 1) *
          (((Ico a (b + (d : ℤ))).card : ℝ) * w.totient)) /
            (((primesInBlock X Y).card : ℝ) * ((1 - ε) * w)) + 1 := by
  obtain ⟨H, hH, hremain, hbudget⟩ := prime_moving_window_explicit_budget
    X Y D a b d w threshold ε hP ht htP hw hwd hε hε1 hD hPbounds hlarge hsmall
  exact ⟨H, hH, coverage_fraction_of_remainder X Y c H threshold hremain hfrac, hbudget⟩

end PrimeShifts
