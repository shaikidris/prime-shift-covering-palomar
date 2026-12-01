module
public import PrimeShifts.WindowDisplacements
@[expose] public section

/-! Reindexing positive window pairs by their displacement. -/

namespace PrimeShifts
open Finset

/-- Positive multiples of the modulus that have nonzero window weight. -/
def forwardWindowShifts (d w : ℕ) : Finset ℤ :=
  (Ico 1 (d : ℤ)).filter (fun h => (w : ℤ) ∣ h)

/-- For one source, reindex its eligible forward targets by their shift. -/
theorem forward_window_source_reindex (A : Finset ℤ) (d w : ℕ) (p : ℤ) :
    (∑ q ∈ A, if p < q ∧ p % (w : ℤ) = q % (w : ℤ) then
      ((d : ℤ) - (q - p)).toNat else 0) =
    ∑ h ∈ forwardWindowShifts d w, if p + h ∈ A then ((d : ℤ) - h).toNat else 0 := by
  classical
  let Q := A.filter (fun q => p < q ∧ p % (w : ℤ) = q % (w : ℤ) ∧ q - p < d)
  let H := (forwardWindowShifts d w).filter (fun h => p + h ∈ A)
  have hleft : (∑ q ∈ A, if p < q ∧ p % (w : ℤ) = q % (w : ℤ) then
      ((d : ℤ) - (q - p)).toNat else 0) =
      ∑ q ∈ Q, ((d : ℤ) - (q - p)).toNat := by
    dsimp [Q]
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hcond : p < q ∧ p % (w : ℤ) = q % (w : ℤ)
    · by_cases hcut : q - p < d
      · simp [hcond, hcut]
      · have hz : ((d : ℤ) - (q - p)).toNat = 0 := Int.toNat_of_nonpos (by omega)
        simp [hcond, hcut, hz]
    · simp only [hcond, ↓reduceIte]
      split_ifs with hc
      · exact False.elim (hcond ⟨hc.1, hc.2.1⟩)
      · rfl
  have hright : (∑ h ∈ forwardWindowShifts d w, if p + h ∈ A then
      ((d : ℤ) - h).toNat else 0) = ∑ h ∈ H, ((d : ℤ) - h).toNat := by
    dsimp [H]
    rw [sum_filter]
  rw [hleft, hright]
  refine sum_bij (fun q _ => q - p) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqA, hpq, hmod, hcut⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨?_, by simpa using hqA⟩
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨by omega, hcut⟩, Int.modEq_iff_dvd.mp hmod⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    omega
  · intro h hh
    obtain ⟨hhJ, hhA⟩ := mem_filter.mp hh
    obtain ⟨hrange, hdvd⟩ := mem_filter.mp hhJ
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hrange
    refine ⟨p + h, ?_, by omega⟩
    apply mem_filter.mpr
    refine ⟨hhA, by omega, ?_, by omega⟩
    exact Int.modEq_iff_dvd.mpr (by simpa using hdvd)
  · intro q hq
    rfl

/-- Regroup all forward pairs into a triangular weight times the number of
sources having a target at that shift. -/
theorem forward_window_pairs_grouped (A : Finset ℤ) (d w : ℕ) :
    (∑ p ∈ A, ∑ q ∈ A, if p < q ∧ p % (w : ℤ) = q % (w : ℤ) then
      ((d : ℤ) - (q - p)).toNat else 0) =
    ∑ h ∈ forwardWindowShifts d w, ((d : ℤ) - h).toNat * (shiftSources A h).card := by
  classical
  calc
    _ = ∑ p ∈ A, ∑ h ∈ forwardWindowShifts d w,
        if p + h ∈ A then ((d : ℤ) - h).toNat else 0 := by
      apply sum_congr rfl
      intro p hp
      exact forward_window_source_reindex A d w p
    _ = ∑ h ∈ forwardWindowShifts d w, ∑ p ∈ A,
        if p + h ∈ A then ((d : ℤ) - h).toNat else 0 := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      rw [← sum_filter]
      simp [shiftSources, Nat.mul_comm]

/-- Exact finite collision identity, grouped by admissible positive shifts. -/
theorem moving_window_collisions_grouped (A : Finset ℤ) (d w : ℕ) :
    (movingWindowCollisions A d w).card = A.card * d +
      2 * (∑ h ∈ forwardWindowShifts d w,
        ((d : ℤ) - h).toNat * (shiftSources A h).card) := by
  rw [moving_window_collisions_triangular, forward_window_pairs_grouped]

/-- Cauchy–Schwarz and the exact grouped energy identity. -/
theorem moving_window_grouped_energy_lower (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.card * d) ^ 2 ≤ (Ico a (b + (d : ℤ))).card * w.totient *
      (A.card * d + 2 * (∑ h ∈ forwardWindowShifts d w,
        ((d : ℤ) - h).toNat * (shiftSources A h).card)) := by
  simpa only [moving_window_collisions_grouped] using
    moving_window_collision_lower A a b d w hw hA hred

/-- The positive shifts of nonzero weight are exactly the multiples
`(j+1)w`, with `j < (d-1)/w`. -/
theorem forward_window_shift_sum_multiples (d w : ℕ) (hw : 0 < w) (f : ℤ → ℕ) :
    (∑ h ∈ forwardWindowShifts d w, f h) =
      ∑ j ∈ range ((d - 1) / w), f (((j + 1) * w : ℕ) : ℤ) := by
  classical
  symm
  refine sum_bij (fun j _ => (((j + 1) * w : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hjlt := mem_range.mp hj
    have hjle : j + 1 ≤ (d - 1) / w := by omega
    have hmul : (j + 1) * w ≤ d - 1 :=
      (Nat.mul_le_mul_right w hjle).trans (Nat.div_mul_le_self (d - 1) w)
    have hpos : 0 < (j + 1) * w := Nat.mul_pos (by omega) hw
    have hlt : (j + 1) * w < d := by omega
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by exact_mod_cast hpos, by exact_mod_cast hlt⟩, ?_⟩
    exact ⟨(j + 1 : ℕ), by push_cast; ring⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have heqN : (j₁ + 1) * w = (j₂ + 1) * w := by exact_mod_cast heq
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hw heqN)
  · intro h hh
    obtain ⟨hrange, hdvd⟩ := mem_filter.mp hh
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hrange
    obtain ⟨k, hk⟩ := hdvd
    have hwZ : (0 : ℤ) < w := by exact_mod_cast hw
    have hkpos : 0 < k := by nlinarith
    let kN := k.toNat
    have hkN : (kN : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hkpos)
    have hkNpos : 0 < kN := by exact_mod_cast (show (0 : ℤ) < kN by omega)
    have hmul_lt : kN * w < d := by
      have : ((kN * w : ℕ) : ℤ) < d := by push_cast; nlinarith [hkN, hk]
      exact_mod_cast this
    have hkle : kN ≤ (d - 1) / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
    refine ⟨kN - 1, mem_range.mpr (by omega), ?_⟩
    have heq : kN - 1 + 1 = kN := Nat.sub_add_cancel hkNpos
    rw [heq]
    push_cast
    nlinarith [hkN, hk]
  · intro j hj
    rfl

/-- The exact finite identity in the manuscript's multiplier indexing. -/
theorem moving_window_collisions_multiples (A : Finset ℤ) (d w : ℕ) (hw : 0 < w) :
    (movingWindowCollisions A d w).card = A.card * d +
      2 * (∑ j ∈ range ((d - 1) / w),
        ((d : ℤ) - (((j + 1) * w : ℕ) : ℤ)).toNat *
          (shiftSources A (((j + 1) * w : ℕ) : ℤ)).card) := by
  rw [moving_window_collisions_grouped, forward_window_shift_sum_multiples d w hw]

/-- Cauchy–Schwarz in multiplier form, retaining the exact diagonal and
triangular weights, without any prime-distribution assumption. -/
theorem moving_window_multiples_energy_lower (A : Finset ℤ) (a b : ℤ) (d w : ℕ)
    (hw : 0 < w) (hA : ∀ p ∈ A, a ≤ p ∧ p < b)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.card * d) ^ 2 ≤ (Ico a (b + (d : ℤ))).card * w.totient *
      (A.card * d + 2 * (∑ j ∈ range ((d - 1) / w),
        ((d : ℤ) - (((j + 1) * w : ℕ) : ℤ)).toNat *
          (shiftSources A (((j + 1) * w : ℕ) : ℤ)).card)) := by
  simpa only [moving_window_collisions_multiples A d w hw] using
    moving_window_collision_lower A a b d w hw hA hred

end PrimeShifts
