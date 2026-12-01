module
public import PrimeShifts.FinitePrimeCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Integer choices for the finite greedy-cover criterion. -/

namespace PrimeShifts

/-- Rounding the natural gain down loses at most a factor of two once the
unrounded gain is at least two. -/
theorem choose_integral_gain (B T t : ℝ) (hB : 0 < B) (hT : 0 < T) (ht : 0 < t)
    (hsize : 8 * B * T ≤ t^2) :
    ∃ gain : ℕ, 0 < gain ∧
      (gain : ℝ) ≤ t^2 / (4*B*T) ∧ t^2 ≤ 8*B*T*gain := by
  let q : ℝ := t^2 / (4*B*T)
  let gain : ℕ := ⌊q⌋₊
  have hden : 0 < 4*B*T := by positivity
  have hq : 2 ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hden).2
    nlinarith
  have hg_upper : (gain : ℝ) ≤ q := Nat.floor_le (by linarith : 0 ≤ q)
  have hfloor := Nat.lt_floor_add_one q
  have hg_lower : q / 2 ≤ (gain : ℝ) := by linarith
  have hgpos : 0 < gain := by
    have hpos : (0 : ℝ) < gain := by linarith
    exact_mod_cast hpos
  refine ⟨gain, hgpos, hg_upper, ?_⟩
  have heq : q * (4*B*T) = t^2 := by dsimp [q]; field_simp
  nlinarith

/-- The rounded gain satisfies the strict finite pair-count criterion when
the diagonal contribution is at most one quarter of the threshold square. -/
theorem integral_gain_meets_criterion (B T N t : ℝ)
    (hB : 0 < B) (hT : 0 < T) (hN : 0 ≤ N) (ht : 0 < t)
    (hdiag : 4*B*N ≤ t^2) (hsize : 8*B*T ≤ t^2) :
    ∃ gain : ℕ, 0 < gain ∧ t^2 ≤ 8*B*T*gain ∧
      B * (N + T * ((gain : ℝ)-1)) < t^2 := by
  obtain ⟨gain, hgpos, hgupper, hglower⟩ := choose_integral_gain B T t hB hT ht hsize
  refine ⟨gain, hgpos, hglower, ?_⟩
  have hden : 0 < 4*B*T := by positivity
  have hmul := (le_div_iff₀ hden).mp hgupper
  have hsq : 0 < t^2 := sq_pos_of_pos ht
  nlinarith

/-- A greedy budget of `floor (N / gain) + 1` both suffices and has the
expected order in the finite parameters. -/
theorem choose_greedy_budget (B T N t : ℝ) (gain : ℕ)
    (hB : 0 < B) (hT : 0 < T) (hN : 0 ≤ N) (ht : 0 < t) (hg : 0 < gain)
    (hgain : t^2 ≤ 8*B*T*gain) :
    ∃ n : ℕ, N < n*gain ∧ (n : ℝ) ≤ 1 + 8*N*B*T / t^2 := by
  have hgpos : (0 : ℝ) < gain := by exact_mod_cast hg
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  let n : ℕ := ⌊N / gain⌋₊ + 1
  have hfloor := Nat.lt_floor_add_one (N / gain)
  have hbudget : N < (n : ℝ) * gain := by
    have h := (div_lt_iff₀ hgpos).mp hfloor
    simpa only [n, Nat.cast_add, Nat.cast_one] using h
  have hn : (n : ℝ) ≤ N / gain + 1 := by
    have h := Nat.floor_le (div_nonneg hN hgpos.le)
    simpa only [n, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right h 1
  have hinv : (1 : ℝ) / gain ≤ 8*B*T / t^2 := by
    apply (div_le_div_iff₀ hgpos ht2).2
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hinv hN
  have hq : N / gain ≤ 8*N*B*T / t^2 := by
    convert hscaled using 1 <;> ring
  refine ⟨n, hbudget, ?_⟩
  linarith

/-- A fraction cover with the gain and number of shifts chosen explicitly
from the pair-count parameters. -/
theorem finite_prime_fraction_cover_with_budget (X Y D c : ℝ)
    (a b d : ℤ) (w threshold : ℕ) (hw : 0 < w) (hwd : (w : ℤ) < d)
    (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ))
    (hB : 0 < (b/d-a/d+1) * (w.totient : ℤ))
    (hdiag : 4 * ((b/d-a/d+1) * (w.totient : ℤ)) *
      ((primesInBlock X Y).card : ℤ) ≤ ((threshold : ℤ)+1)^2)
    (hsize : 8 * ((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1) ≤
      ((threshold : ℤ)+1)^2) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) ∧
      (H.card : ℝ) ≤ 1 +
        8 * ((primesInBlock X Y).card : ℝ) *
          (((b/d-a/d+1) * (w.totient : ℤ) : ℤ) : ℝ) * ((2*(d/w)+1 : ℤ) : ℝ) /
            ((threshold : ℝ)+1)^2 := by
  let Bi : ℤ := (b/d-a/d+1) * (w.totient : ℤ)
  let Ti : ℤ := 2*(d/w)+1
  let B : ℝ := (Bi : ℝ)
  let T : ℝ := (Ti : ℝ)
  let N : ℝ := ((primesInBlock X Y).card : ℝ)
  let t : ℝ := (threshold : ℝ)+1
  have hBr : 0 < B := Int.cast_pos.mpr hB
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 ≤ d := by omega
  have hTi : (0 : ℤ) < 2*(d/w)+1 := by
    have h := Int.ediv_nonneg hd hwz.le
    omega
  have hTr : 0 < T := Int.cast_pos.mpr hTi
  have hNr : 0 ≤ N := by dsimp [N]; positivity
  have htr : 0 < t := by dsimp [t]; positivity
  have hdiagR : 4*B*N ≤ t^2 := by
    have hh : ((4*Bi*((primesInBlock X Y).card : ℤ) : ℤ) : ℝ) ≤
        (((threshold : ℤ)+1)^2 : ℤ) := Int.cast_le.mpr hdiag
    push_cast at hh
    exact hh
  have hsizeR : 8*B*T ≤ t^2 := by
    have hh : ((8*Bi*Ti : ℤ) : ℝ) ≤ (((threshold : ℤ)+1)^2 : ℤ) := Int.cast_le.mpr hsize
    push_cast at hh
    exact hh
  obtain ⟨gain, hg, hglower, hcriterion⟩ :=
    integral_gain_meets_criterion B T N t hBr hTr hNr htr hdiagR hsizeR
  obtain ⟨n, hbudget, hn⟩ := choose_greedy_budget B T N t gain hBr hTr hNr htr hg hglower
  have hbudgetN : (primesInBlock X Y).card < n*gain := by
    dsimp [N] at hbudget
    exact_mod_cast hbudget
  have hcriterionZ : (b/d-a/d+1) * (w.totient : ℤ) *
      (((primesInBlock X Y).card : ℤ) + (2*(d/w)+1) * ((gain : ℤ)-1)) <
        ((threshold : ℤ)+1)^2 := by
    have hh : ((Bi * (((primesInBlock X Y).card : ℤ) + Ti * ((gain : ℤ)-1)) : ℤ) : ℝ) <
        ((((threshold : ℤ)+1)^2 : ℤ) : ℝ) := by
      push_cast
      exact hcriterion
    exact Int.cast_lt.mp hh
  obtain ⟨H, hH, hcard, hcover⟩ := finite_prime_fraction_cover_from_buckets
    X Y D c a b d w threshold gain n hw hwd hD hab hlarge hinterval hbudgetN hcriterionZ hfrac
  refine ⟨H, hH, hcover, ?_⟩
  have hcardR : (H.card : ℝ) ≤ n := by exact_mod_cast hcard
  exact hcardR.trans hn

end PrimeShifts
