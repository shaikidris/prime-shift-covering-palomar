module
public import PrimeShifts.GainChoice
@[expose] public section

/-! Algebraic estimates for the finite covering criterion. -/

namespace PrimeShifts

/-- If the pair-count parameters have product at most `9Y`, a lower bound
on the threshold in prime-supply scale makes the rounding condition automatic. -/
theorem rounding_criterion_from_supply (B T Y L s t : ℝ)
    (hL : 0 < L) (hY : 0 ≤ Y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hBT : B*T ≤ 9*Y) (hsupply : s*Y ≤ t*L)
    (hscale : 72*L^2 ≤ s^2*Y) : 8*B*T ≤ t^2 := by
  have hsq : (s*Y)^2 ≤ (t*L)^2 := by nlinarith [mul_nonneg hs hY, mul_nonneg ht hL.le]
  have hscale' := mul_le_mul_of_nonneg_right hscale hY
  have hBT' := mul_le_mul_of_nonneg_right hBT (show 0 ≤ 8*L^2 by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  nlinarith

/-- A small modulus-to-window ratio and prime supply control the diagonal
term in the finite criterion. -/
theorem diagonal_criterion_from_supply (B d Y W N L lam ρ t : ℝ)
    (hd : 0 < d) (hW : 0 ≤ W) (hN : 0 ≤ N) (hL : 0 < L)
    (hlam : 0 < lam) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (hbucket : B*d ≤ 3*Y*W) (hsupply : lam*Y ≤ N*L)
    (hthreshold : ρ*N ≤ t) (hsmall : 12*L*W ≤ ρ^2*lam*d) :
    4*B*N ≤ t^2 := by
  have h1 := mul_le_mul_of_nonneg_right hbucket (show 0 ≤ 4*lam*N by positivity)
  have h2 := mul_le_mul_of_nonneg_right hsupply (show 0 ≤ 12*W*N by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N^2 by positivity)
  have hsq : (ρ*N)^2 ≤ t^2 := by nlinarith [mul_nonneg hρ hN]
  have h4 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ lam*d by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < lam*d by positivity)
  nlinarith

/-- Two square bounds control the mixed term needed for the diagonal
criterion. -/
theorem mixed_ratio_of_square_bounds (d L W k : ℝ) (hL : 0 ≤ L)
    (hW : W^2*L ≤ d) (hk : k^2*L ≤ d) : k*L*W ≤ d := by
  have h := mul_nonneg (sq_nonneg (k-W)) hL
  nlinarith

/-- The primorial square bound implies the required small-modulus condition
once the window-to-log ratio exceeds a fixed constant. -/
theorem diagonal_smallness_from_square_bounds (d L W lam ρ : ℝ)
    (hL : 0 ≤ L) (hlam : 0 < lam) (hρ : 0 < ρ)
    (hW : W^2*L ≤ d) (hlarge : (12/(ρ^2*lam))^2*L ≤ d) :
    12*L*W ≤ ρ^2*lam*d := by
  have hcoef : 0 < ρ^2*lam := by positivity
  have hmixed := mixed_ratio_of_square_bounds d L W (12/(ρ^2*lam)) hL hW hlarge
  have hscaled := mul_le_mul_of_nonneg_left hmixed hcoef.le
  have heq : (ρ^2*lam) * ((12/(ρ^2*lam))*L*W) = 12*L*W := by field_simp
  rw [heq] at hscaled
  exact hscaled

/-- Prime supply and the totient-saving product estimate convert the finite
list-size bound to the expected `L * φ(W)/W` scale. -/
theorem finite_budget_le_totient_scale (B T Y W φ N L lam ρ t : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hφ : 0 ≤ φ) (hW : 0 < W)
    (hN : 0 < N) (hL : 0 ≤ L) (hlam : 0 < lam) (hρ : 0 < ρ) (ht : 0 < t)
    (hproduct : B*T*W ≤ 9*Y*φ) (hsupply : lam*Y ≤ N*L)
    (hthreshold : ρ*N ≤ t) :
    8*N*B*T/t^2 ≤ (72/(ρ^2*lam))*L*(φ/W) := by
  have hrhoN : 0 < ρ^2*N := by positivity
  have ht2 : 0 < t^2 := by positivity
  have hsq : (ρ*N)^2 ≤ t^2 := by nlinarith [mul_pos hρ hN]
  have hfirst : 8*N*B*T/t^2 ≤ 8*B*T/(ρ^2*N) := by
    apply (div_le_div_iff₀ ht2 hrhoN).2
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8*B*T by positivity)
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hproduct (show 0 ≤ 8*lam by positivity)
  have hsup := mul_le_mul_of_nonneg_right hsupply (show 0 ≤ 72*φ by positivity)
  have hbase : 8*lam*B*T*W ≤ 72*N*L*φ := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hbase (show 0 ≤ ρ^2 by positivity)
  have hden : 0 < ρ^2*lam*W := by positivity
  have hsecond : 8*B*T/(ρ^2*N) ≤ 72*L*φ/(ρ^2*lam*W) := by
    apply (div_le_div_iff₀ hrhoN hden).2
    nlinarith
  have heq : 72*L*φ/(ρ^2*lam*W) = (72/(ρ^2*lam))*L*(φ/W) := by ring
  exact hfirst.trans (hsecond.trans_eq heq)

/-- A reciprocal double-logarithmic totient estimate turns the finite budget
into the main theorem's `L/g` order. -/
theorem finite_budget_le_double_log_scale (B T Y W φ N L lam ρ t K g : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hφ : 0 ≤ φ) (hW : 0 < W)
    (hN : 0 < N) (hL : 0 ≤ L) (hlam : 0 < lam) (hρ : 0 < ρ) (ht : 0 < t)
    (hK : 0 ≤ K) (hg : 0 < g) (hgL : g ≤ L)
    (hproduct : B*T*W ≤ 9*Y*φ) (hsupply : lam*Y ≤ N*L)
    (hthreshold : ρ*N ≤ t) (hratio : φ/W ≤ K/g) :
    1 + 8*N*B*T/t^2 ≤ (1 + (72*K)/(ρ^2*lam)) * (L/g) := by
  have hbase := finite_budget_le_totient_scale B T Y W φ N L lam ρ t
    hB hT hφ hW hN hL hlam hρ ht hproduct hsupply hthreshold
  have hcoef : 0 ≤ (72/(ρ^2*lam))*L := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hratio hcoef
  have hLdiv : 1 ≤ L/g := (one_le_div hg).2 hgL
  have heq : ((72/(ρ^2*lam))*L) * (K/g) =
      ((72*K)/(ρ^2*lam)) * (L/g) := by ring
  rw [heq] at hscaled
  nlinarith

end PrimeShifts
