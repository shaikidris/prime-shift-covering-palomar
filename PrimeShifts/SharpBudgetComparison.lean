module
public import PrimeShifts.SharpThreshold
@[expose] public section

/-! Pointwise normalization of the sharp finite budget. -/

namespace PrimeShifts

/-- The finite budget separates into the threshold, geometry, totient and
prime-supply factors, with the one-shift rounding term retained. -/
theorem sharp_budget_normalized_le
    (N T S φ W Y L g ε lam : ℝ)
    (hN : 0 < N) (hT : 0 < T) (hTN : T ≤ N)
    (hS : 0 ≤ S) (hφ : 0 ≤ φ) (hW : 0 < W) (hY : 0 < Y)
    (hL : 0 < L) (hg : 0 ≤ g) (hε : ε < 1) (hlam : 0 < lam)
    (hsupply : lam * Y ≤ N * L) :
    ((((N / T - 1) * (S * φ)) / (N * ((1 - ε) * W)) + 1) * (g / L)) ≤
      ((N / T - 1) * (S / Y) * ((φ / W) * g)) / (lam * (1 - ε)) + g / L := by
  have hpot : 0 ≤ N / T - 1 := sub_nonneg.mpr ((one_le_div hT).2 hTN)
  have hεpos : 0 < 1 - ε := by linarith
  have hsupply' : Y / (N * L) ≤ 1 / lam := by
    apply (div_le_div_iff₀ (mul_pos hN hL) hlam).2
    nlinarith
  let F := (N / T - 1) * (S / Y) * ((φ / W) * g) / (1 - ε)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hmul := mul_le_mul_of_nonneg_left hsupply' hF
  have hidentity : ((((N / T - 1) * (S * φ)) / (N * ((1 - ε) * W)) + 1) * (g / L)) =
      F * (Y / (N * L)) + g / L := by
    dsimp [F]
    field_simp
  have hbound : F * (1 / lam) =
      ((N / T - 1) * (S / Y) * ((φ / W) * g)) / (lam * (1 - ε)) := by
    dsimp [F]
    field_simp
  rw [hidentity, ← hbound]
  linarith

end PrimeShifts
