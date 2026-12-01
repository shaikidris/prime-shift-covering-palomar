module
public import PrimeShifts.CardinalityObstruction
@[expose] public section

/-! Analytic inequalities for inverting the cardinality obstruction. -/

namespace PrimeShifts

/-- A uniform estimate for the logarithmic loss when the list is small. -/
theorem log_le_two_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) hx)
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0] at h
  linarith

/-- The small-list logarithm is controlled by the geometric mean. -/
theorem card_log_ratio_le (k L : ℝ) (hk : 0 < k) (hkL : k ≤ L) :
    k * Real.log (L / k) ≤ 2 * Real.sqrt (k * L) := by
  have hratio : 1 ≤ L / k := (one_le_div hk).2 hkL
  have h := mul_le_mul_of_nonneg_left (log_le_two_sqrt (L / k) hratio) hk.le
  have heq : k * Real.sqrt (L / k) = Real.sqrt (k * L) := by
    have hk0 : 0 ≤ k := hk.le
    calc
      k * Real.sqrt (L / k) =
          (Real.sqrt k * Real.sqrt k) * Real.sqrt (L / k) := by rw [Real.mul_self_sqrt hk0]
      _ = Real.sqrt k * (Real.sqrt k * Real.sqrt (L / k)) := by ring
      _ = Real.sqrt k * Real.sqrt L := by
        rw [← Real.sqrt_mul hk0, show k * (L / k) = L by field_simp]
      _ = Real.sqrt (k * L) := by rw [Real.sqrt_mul hk0]
  nlinarith

/-- The increment of the logarithm is at most the increment of its argument
when the base is at least one. -/
theorem log_add_le_log_add (A B : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    Real.log (A + B) ≤ Real.log A + B := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hquot : 0 ≤ B / A := div_nonneg hB hA0.le
  have hp : 0 < 1 + B / A := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hb : B / A ≤ B := (div_le_self hB hA)
  have heq : A + B = A * (1 + B / A) := by field_simp
  rw [heq, Real.log_mul (ne_of_gt hA0) (ne_of_gt hp)]
  linarith

/-- Separate the radius scale from the small-list logarithmic loss. -/
theorem split_cardinality_log (R L k : ℝ) (hk : 0 < k) (hkL : k ≤ L)
    (hLR : L ≤ R) :
    k * Real.log (Real.log (R / k) + 4) ≤
      k * Real.log (Real.log (R / L) + 4) + 2 * Real.sqrt (k * L) := by
  have hL : 0 < L := lt_of_lt_of_le hk hkL
  have hu : 1 ≤ R / L := (one_le_div hL).2 hLR
  have hv : 1 ≤ L / k := (one_le_div hk).2 hkL
  have ha : 1 ≤ Real.log (R / L) + 4 := by
    have := Real.log_nonneg hu
    linarith
  have hb : 0 ≤ Real.log (L / k) := Real.log_nonneg hv
  have hsplit : Real.log (R / k) = Real.log (R / L) + Real.log (L / k) := by
    rw [← Real.log_mul (ne_of_gt (lt_of_lt_of_le (by norm_num) hu))
      (ne_of_gt (lt_of_lt_of_le (by norm_num) hv))]
    congr 1
    field_simp
  have hlog := log_add_le_log_add (Real.log (R / L) + 4) (Real.log (L / k)) ha hb
  have hscaled := mul_le_mul_of_nonneg_left hlog hk.le
  have hloss := card_log_ratio_le k L hk hkL
  rw [hsplit]
  have hreorder : Real.log (R / L) + Real.log (L / k) + 4 =
      Real.log (R / L) + 4 + Real.log (L / k) := by ring
  rw [hreorder]
  nlinarith

/-- Weighted AM-GM makes the square-root loss absorbable into the main term. -/
theorem sqrt_loss_le (k L t : ℝ) (hk : 0 ≤ k) (hL : 0 ≤ L) (ht : 0 < t) :
    2 * Real.sqrt (k * L) ≤ t * k + L / t := by
  apply two_mul_le_add_of_sq_le_mul (mul_nonneg ht.le hk) (div_nonneg hL ht.le)
  rw [Real.sq_sqrt (mul_nonneg hk hL)]
  field_simp
  exact le_rfl

/-- A positive obstruction forces a linear bound in the list cardinality;
the remaining denominator now depends on `R / L`, not on the list size. -/
theorem linearize_cardinality_obstruction (R L k a b : ℝ)
    (hk : 0 < k) (hkL : k ≤ L) (hLR : L ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hobs : a * L ≤ b * (k * Real.log (Real.log (R / k) + 4))) :
    a * L / 2 ≤ b * k * (Real.log (Real.log (R / L) + 4) + 2 * b / a) := by
  have hL : 0 ≤ L := (lt_of_lt_of_le hk hkL).le
  have ht : 0 < 2 * b / a := by positivity
  have hs := sqrt_loss_le k L (2*b/a) hk.le hL ht
  have hsplit := split_cardinality_log R L k hk hkL hLR
  have hbound := mul_le_mul_of_nonneg_left hsplit hb.le
  have hcancel : b * (L / (2*b/a)) = a * L / 2 := by field_simp
  nlinarith

/-- Once the outer logarithm is at least one, the linearized denominator
is bounded by a constant multiple of the paper's double logarithm. -/
theorem normalized_cardinality_obstruction (R L k a b : ℝ)
    (hk : 0 < k) (hkL : k ≤ L) (hLR : L ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hlog : 1 ≤ Real.log (R / L)) (hloglog : 1 ≤ Real.log (Real.log (R / L)))
    (hobs : a * L ≤ b * (k * Real.log (Real.log (R / k) + 4))) :
    a * L / 2 ≤ b * k * (5 + 2 * b / a) * Real.log (Real.log (R / L)) := by
  have hlin := linearize_cardinality_obstruction R L k a b hk hkL hLR ha hb hobs
  have hlogadd := log_add_le_log_add (Real.log (R / L)) 4 hlog (by norm_num)
  have ht : 0 ≤ 2 * b / a := by positivity
  have hmul := mul_le_mul_of_nonneg_left hloglog ht
  have hden : Real.log (Real.log (R / L) + 4) + 2*b/a ≤
      (5 + 2*b/a) * Real.log (Real.log (R / L)) := by nlinarith
  have hbnd := mul_le_mul_of_nonneg_left hden (show 0 ≤ b*k by positivity)
  nlinarith

/-- Uniform inversion of the obstruction, including both small and large lists. -/
theorem invert_cardinality_obstruction (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L k : ℝ,
      0 < L → L ≤ R → 0 < k →
      1 ≤ Real.log (R / L) → 1 ≤ Real.log (Real.log (R / L)) →
      a * L ≤ b * (k * Real.log (Real.log (R / k) + 4)) →
      C * (L / Real.log (Real.log (R / L))) ≤ k := by
  let A : ℝ := 5 + 2*b/a
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := min 1 (a / (2*b*A))
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : C ≤ 1 := min_le_left _ _
  have hC2 : C ≤ a / (2*b*A) := min_le_right _ _
  refine ⟨C, hC, ?_⟩
  intro R L k hL hLR hk hlog hloglog hobs
  have hv : 0 < Real.log (Real.log (R/L)) := by linarith
  have hq : 0 ≤ L / Real.log (Real.log (R/L)) := by positivity
  by_cases hkL : k ≤ L
  · have hnorm := normalized_cardinality_obstruction R L k a b hk hkL hLR ha hb hlog hloglog hobs
    change a * L / 2 ≤ b * k * A * Real.log (Real.log (R / L)) at hnorm
    have hsmall : (a / (2*b*A)) * (L / Real.log (Real.log (R/L))) ≤ k := by
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      apply (div_le_iff₀ hv).2
      apply (div_le_iff₀ (show 0 < 2*b*A by positivity)).2
      nlinarith
    exact (mul_le_mul_of_nonneg_right hC2 hq).trans hsmall
  · have hqL : L / Real.log (Real.log (R/L)) ≤ L := div_le_self hL.le hloglog
    have hcq : C * (L / Real.log (Real.log (R/L))) ≤ L / Real.log (Real.log (R/L)) := by
      nlinarith
    exact hcq.trans (hqL.trans (le_of_lt (lt_of_not_ge hkL)))

/-- Doubling the radius changes its double logarithm by at most a factor two
once the double logarithm has reached one. -/
theorem loglog_double_le (u : ℝ) (hu : 0 < u) (hlog : 1 ≤ Real.log u)
    (hloglog : 1 ≤ Real.log (Real.log u)) :
    Real.log (Real.log (2*u)) ≤ 2 * Real.log (Real.log u) := by
  have htwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2u : Real.log (2*u) = Real.log 2 + Real.log u := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hu)]
  have hlogpos : 0 < Real.log u := by linarith
  have houter : Real.log (Real.log (2*u)) ≤ Real.log (2 * Real.log u) := by
    apply Real.log_le_log
    · rw [hlog2u]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    · rw [hlog2u]
      linarith
  have hlogmul : Real.log (2 * Real.log u) = Real.log 2 + Real.log (Real.log u) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogpos)]
  rw [hlogmul] at houter
  linarith

/-- Inversion using the paper's radius `D`, while allowing the obstruction to
use the signed-list radius `2 * D`. -/
theorem invert_cardinality_paper_scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ D L k : ℝ, 0 < L → L ≤ D → 0 < k →
      1 ≤ Real.log (D / L) → 1 ≤ Real.log (Real.log (D / L)) →
      a * L ≤ b * (k * Real.log (Real.log ((2*D) / k) + 4)) →
      C * (L / Real.log (Real.log (D / L))) ≤ k := by
  obtain ⟨C, hC, hinv⟩ := invert_cardinality_obstruction a b ha hb
  refine ⟨C/2, by positivity, ?_⟩
  intro D L k hL hLD hk hlog hloglog hobs
  have hD : 0 < D := lt_of_lt_of_le hL hLD
  have hu : 0 < D/L := by positivity
  have hratio : (2*D)/L = 2*(D/L) := by ring
  have hlog_le : Real.log (D/L) ≤ Real.log (2*(D/L)) := by
    apply Real.log_le_log hu
    nlinarith
  have hlog2 : 1 ≤ Real.log ((2*D)/L) := by rw [hratio]; linarith
  have hloglog_le : Real.log (Real.log (D/L)) ≤ Real.log (Real.log ((2*D)/L)) := by
    apply Real.log_le_log (show 0 < Real.log (D/L) by linarith)
    rw [hratio]
    exact hlog_le
  have hloglog2 : 1 ≤ Real.log (Real.log ((2*D)/L)) := by linarith
  have hkbound := hinv (2*D) L k hL (by linarith) hk hlog2 hloglog2 hobs
  have hupper : Real.log (Real.log ((2*D)/L)) ≤ 2 * Real.log (Real.log (D/L)) := by
    rw [hratio]
    exact loglog_double_le (D/L) hu hlog hloglog
  have hpos1 : 0 < Real.log (Real.log (D/L)) := by linarith
  have hpos2 : 0 < Real.log (Real.log ((2*D)/L)) := by linarith
  have hcompare : (C/2) * (L / Real.log (Real.log (D/L))) ≤
      C * (L / Real.log (Real.log ((2*D)/L))) := by
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ C*L by positivity) hpos2 hupper
    convert hdiv using 1 <;> field_simp
  exact hcompare.trans hkbound

end PrimeShifts
