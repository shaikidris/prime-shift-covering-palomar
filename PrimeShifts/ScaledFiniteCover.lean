module
public import PrimeShifts.CoverCriterion
@[expose] public section

/-! The finite fraction cover at the prime-supply and totient-ratio scale. -/

namespace PrimeShifts

/-- Rounding down the allowed uncovered mass preserves the coverage fraction
and supplies the threshold lower bound used by the pair estimate. -/
theorem choose_fraction_threshold (N c : ℝ) (hN : 0 ≤ N) (hc : c ≤ 1) :
    ∃ threshold : ℕ, c*N + threshold ≤ N ∧ (1-c)*N ≤ (threshold : ℝ)+1 := by
  let threshold : ℕ := ⌊(1-c)*N⌋₊
  have hmass : 0 ≤ (1-c)*N := mul_nonneg (by linarith) hN
  have hfloor : (threshold : ℝ) ≤ (1-c)*N := Nat.floor_le hmass
  have hceil := Nat.lt_floor_add_one ((1-c)*N)
  refine ⟨threshold, ?_, ?_⟩
  · nlinarith
  · exact hceil.le

/-- Under explicit finite scale estimates, the greedy construction covers
the desired fraction with the same `L/g` order as the manuscript. -/
theorem finite_fraction_cover_at_scale (X Y D c L lam ρ K g : ℝ)
    (a b d y : ℤ) (w threshold : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) < d) (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlen : b-a ≤ y) (hdy : d ≤ y)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ))
    (hB : 0 < (b/d-a/d+1) * (w.totient : ℤ))
    (hdiag : 4 * ((b/d-a/d+1) * (w.totient : ℤ)) *
      ((primesInBlock X Y).card : ℤ) ≤ ((threshold : ℤ)+1)^2)
    (hsize : 8 * ((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1) ≤
      ((threshold : ℤ)+1)^2)
    (hN : 0 < (primesInBlock X Y).card) (hL : 0 ≤ L)
    (hlam : 0 < lam) (hρ : 0 < ρ) (hK : 0 ≤ K) (hg : 0 < g) (hgL : g ≤ L)
    (hsupply : lam * (y : ℝ) ≤ ((primesInBlock X Y).card : ℝ) * L)
    (hthreshold : ρ * ((primesInBlock X Y).card : ℝ) ≤ (threshold : ℝ)+1)
    (hratio : (w.totient : ℝ) / w ≤ K/g) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) ∧
      (H.card : ℝ) ≤ (1 + (72*K)/(ρ^2*lam)) * (L/g) := by
  let Bi : ℤ := (b/d-a/d+1) * (w.totient : ℤ)
  let Ti : ℤ := 2*(d/w)+1
  let B : ℝ := (Bi : ℝ)
  let T : ℝ := (Ti : ℝ)
  let N : ℝ := ((primesInBlock X Y).card : ℝ)
  let t : ℝ := (threshold : ℝ)+1
  have hBr : 0 ≤ B := (Int.cast_pos.mpr hB).le
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 ≤ d := by omega
  have hTi : (0 : ℤ) ≤ Ti := by
    dsimp [Ti]
    have hh := Int.ediv_nonneg hd hwz.le
    omega
  have hTr : 0 ≤ T := by dsimp [T]; exact_mod_cast hTi
  have hNr : 0 < N := by dsimp [N]; exact_mod_cast hN
  have htr : 0 < t := by dsimp [t]; positivity
  have hwr : 0 < (w : ℝ) := by exact_mod_cast hw
  have hproduct : B*T*(w : ℝ) ≤ 9*(y : ℝ)*(w.totient : ℝ) := by
    have hz := bucket_shift_product_totient_bound_nine a b d y w hw (by omega) hab hlen hdy
    have hr : ((Bi*Ti*(w : ℤ) : ℤ) : ℝ) ≤ ((9*y*(w.totient : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr hz
    push_cast at hr
    exact hr
  obtain ⟨H, hH, hcover, hbound⟩ := finite_prime_fraction_cover_with_budget
    X Y D c a b d w threshold hw hwd hD hab hlarge hinterval hfrac hB hdiag hsize
  refine ⟨H, hH, hcover, ?_⟩
  apply hbound.trans
  exact finite_budget_le_double_log_scale B T (y : ℝ) w w.totient N L lam ρ t K g
    hBr hTr (by positivity) hwr hNr hL hlam hρ htr hK hg hgL hproduct hsupply hthreshold hratio

/-- A scale-form criterion for the finite cover, avoiding the raw rounded
gain inequalities in the caller. -/
theorem finite_fraction_cover_from_scale (X Y D c L lam ρ K g : ℝ)
    (a b d y : ℤ) (w threshold : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) < d) (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlen : b-a ≤ y) (hdy : d ≤ y)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hfrac : c * ((primesInBlock X Y).card : ℝ) + threshold ≤
      ((primesInBlock X Y).card : ℝ))
    (hB : 0 < (b/d-a/d+1) * (w.totient : ℤ))
    (hN : 0 < (primesInBlock X Y).card) (hL : 0 < L)
    (hlam : 0 < lam) (hρ : 0 < ρ) (hK : 0 ≤ K) (hg : 0 < g) (hgL : g ≤ L)
    (hsupply : lam * (y : ℝ) ≤ ((primesInBlock X Y).card : ℝ) * L)
    (hthreshold : ρ * ((primesInBlock X Y).card : ℝ) ≤ (threshold : ℝ)+1)
    (hsmall : 12*L*w ≤ ρ^2*lam*d)
    (hscale : 72*L^2 ≤ (ρ*lam)^2*(y : ℝ))
    (hratio : (w.totient : ℝ) / w ≤ K/g) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) ∧
      (H.card : ℝ) ≤ (1 + (72*K)/(ρ^2*lam)) * (L/g) := by
  let Bi : ℤ := (b/d-a/d+1) * (w.totient : ℤ)
  let Ti : ℤ := 2*(d/w)+1
  let B : ℝ := (Bi : ℝ)
  let T : ℝ := (Ti : ℝ)
  let N : ℝ := ((primesInBlock X Y).card : ℝ)
  let t : ℝ := (threshold : ℝ)+1
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by omega
  have hdy' : 0 ≤ y := by omega
  have hY : 0 ≤ (y : ℝ) := by exact_mod_cast hdy'
  have hW : 0 ≤ (w : ℝ) := by positivity
  have hNr : 0 ≤ N := by dsimp [N]; positivity
  have htr : 0 ≤ t := by dsimp [t]; positivity
  have hbucketZ : Bi*d ≤ 3*y*w := by
    have h := bucket_parameter_mul_le a b d w hd hab
    have hlen' : b-a+2*d ≤ 3*y := by omega
    have hh := mul_le_mul_of_nonneg_right hlen' (le_of_lt hwz)
    exact h.trans hh
  have hbucket : B*(d : ℝ) ≤ 3*(y : ℝ)*w := by
    have hh : ((Bi*d : ℤ) : ℝ) ≤ ((3*y*(w : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hbucketZ
    push_cast at hh
    exact hh
  have hdiagR : 4*B*N ≤ t^2 := diagonal_criterion_from_supply B d y w N L lam ρ t
    (by exact_mod_cast hd) hW hNr hL hlam hρ.le htr hbucket hsupply hthreshold hsmall
  have hdiagZ : 4*Bi*((primesInBlock X Y).card : ℤ) ≤ ((threshold : ℤ)+1)^2 := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact hdiagR
  have hBTZ := bucket_shift_parameter_product_le_nine a b d y w hw (by omega) hab hlen hdy
  have hBT : B*T ≤ 9*(y : ℝ) := by
    have hh : ((Bi*Ti : ℤ) : ℝ) ≤ ((9*y : ℤ) : ℝ) := Int.cast_le.mpr hBTZ
    push_cast at hh
    exact hh
  have hsupply' : (ρ*lam)*(y : ℝ) ≤ t*L := by
    have h1 := mul_le_mul_of_nonneg_left hsupply hρ.le
    have h2 := mul_le_mul_of_nonneg_right hthreshold hL.le
    nlinarith
  have hsizeR : 8*B*T ≤ t^2 := rounding_criterion_from_supply B T y L (ρ*lam) t
    hL hY (by positivity) htr hBT hsupply' hscale
  have hsizeZ : 8*Bi*Ti ≤ ((threshold : ℤ)+1)^2 := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact hsizeR
  exact finite_fraction_cover_at_scale X Y D c L lam ρ K g a b d y w threshold
    hw hwd hD hab hlen hdy hlarge hinterval hfrac hB hdiagZ hsizeZ hN hL.le
    hlam hρ hK hg hgL hsupply hthreshold hratio

/-- The scale-form cover with its stopping threshold selected from `c`. -/
theorem finite_fraction_cover_from_scale_selected_threshold (X Y D c L lam K g : ℝ)
    (a b d y : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) < d) (hD : (d : ℝ) ≤ D) (hab : a ≤ b)
    (hlen : b-a ≤ y) (hdy : d ≤ y)
    (hlarge : ∀ p ∈ primesInBlock X Y, w < p)
    (hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b)
    (hB : 0 < (b/d-a/d+1) * (w.totient : ℤ))
    (hN : 0 < (primesInBlock X Y).card) (hc : c < 1) (hL : 0 < L)
    (hlam : 0 < lam) (hK : 0 ≤ K) (hg : 0 < g) (hgL : g ≤ L)
    (hsupply : lam * (y : ℝ) ≤ ((primesInBlock X Y).card : ℝ) * L)
    (hsmall : 12*L*w ≤ (1-c)^2*lam*d)
    (hscale : 72*L^2 ≤ ((1-c)*lam)^2*(y : ℝ))
    (hratio : (w.totient : ℝ) / w ≤ K/g) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧
      c * ((primesInBlock X Y).card : ℝ) ≤ ((coveredPrimesInBlock X Y H).card : ℝ) ∧
      (H.card : ℝ) ≤ (1 + (72*K)/((1-c)^2*lam)) * (L/g) := by
  obtain ⟨threshold, hfrac, hthreshold⟩ :=
    choose_fraction_threshold ((primesInBlock X Y).card : ℝ) c (by positivity) hc.le
  exact finite_fraction_cover_from_scale X Y D c L lam (1-c) K g a b d y w threshold
    hw hwd hD hab hlen hdy hlarge hinterval hfrac hB hN hL hlam (by linarith)
    hK hg hgL hsupply hthreshold hsmall hscale hratio

end PrimeShifts
