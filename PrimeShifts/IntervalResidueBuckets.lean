module
public import PrimeShifts.FiberPairCount
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient
@[expose] public section

/-! Interval and residue buckets for the finite upper-bound construction. -/

namespace PrimeShifts
open Finset

/-- Two points share a bucket if they lie in the same `d`-window and the
same residue class modulo `w`. -/
def intervalResidueBucket (d w p : ℤ) : ℤ × ℤ := (p / d, p % w)

/-- Nonzero multiples of `w` whose magnitude is less than `d`. -/
def intervalResidueShifts (d w : ℤ) : Finset ℤ :=
  (Icc (1-d) (d-1)).filter fun h => h ≠ 0 ∧ w ∣ h

/-- Equal interval and residue buckets give a nonzero admissible candidate
displacement whenever the two points are distinct. -/
theorem same_bucket_difference_mem (d w p q : ℤ) (hd : 0 < d)
    (heq : intervalResidueBucket d w p = intervalResidueBucket d w q)
    (hpq : p ≠ q) : q-p ∈ intervalResidueShifts d w := by
  have hquot : p / d = q / d := congrArg Prod.fst heq
  have hmod : p % w = q % w := congrArg Prod.snd heq
  have hp0 : 0 ≤ p % d := Int.emod_nonneg _ (ne_of_gt hd)
  have hq0 : 0 ≤ q % d := Int.emod_nonneg _ (ne_of_gt hd)
  have hpd : p % d < d := Int.emod_lt_of_pos _ hd
  have hqd : q % d < d := Int.emod_lt_of_pos _ hd
  have hp := Int.emod_add_mul_ediv p d
  have hq := Int.emod_add_mul_ediv q d
  rw [hquot] at hp
  have hleft : 1-d ≤ q-p := by omega
  have hright : q-p ≤ d-1 := by omega
  have hdvd : w ∣ q-p := Int.modEq_iff_dvd.mp hmod
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hleft, hright⟩, ?_, hdvd⟩
  intro hzero
  apply hpq
  omega

/-- The candidate list is nonempty as soon as the window is wider than its modulus. -/
theorem intervalResidueShifts_nonempty (d w : ℤ) (hw : 0 < w) (hwd : w < d) :
    (intervalResidueShifts d w).Nonempty := by
  refine ⟨w, ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ne_of_gt hw, dvd_rfl⟩

/-- There are at most `2 * (d / w) + 1` candidate multiples. -/
theorem intervalResidueShifts_card_le (d w : ℤ) (hw : 0 < w) (hwd : w < d) :
    ((intervalResidueShifts d w).card : ℤ) ≤ 2 * (d / w) + 1 := by
  let m := d / w
  have hm : 0 ≤ m := Int.ediv_nonneg (by omega) (le_of_lt hw)
  let indices : Finset ℤ := Icc (-m) m
  have hsub : intervalResidueShifts d w ⊆ indices.image (fun k => w*k) := by
    intro h hh
    obtain ⟨hrange, _, hdvd⟩ := mem_filter.mp hh
    obtain ⟨hl, hr⟩ := mem_Icc.mp hrange
    obtain ⟨k, rfl⟩ := hdvd
    have hkup : k ≤ m := by
      apply (Int.le_ediv_iff_mul_le hw).2
      nlinarith
    have hklow : -k ≤ m := by
      apply (Int.le_ediv_iff_mul_le hw).2
      nlinarith
    apply mem_image.mpr
    refine ⟨k, mem_Icc.mpr ⟨by omega, hkup⟩, rfl⟩
  have hcard : (intervalResidueShifts d w).card ≤ indices.card :=
    (card_le_card hsub).trans card_image_le
  have hcard' : ((intervalResidueShifts d w).card : ℤ) ≤ (indices.card : ℤ) := by
    exact_mod_cast hcard
  have hind : (indices.card : ℤ) = 2*m + 1 := by
    dsimp [indices]
    rw [Int.card_Icc_of_le (-m) m (by omega)]
    ring
  linarith

/-- The multiplier in the shift-count bound is at most three window lengths
after multiplication by the modulus. -/
theorem shift_multiplier_mul_le (d w : ℤ) (hw : 0 < w) (hwd : w ≤ d) :
    (2*(d/w)+1)*w ≤ 3*d := by
  have hrem := Int.emod_nonneg d (ne_of_gt hw)
  have hdiv := Int.emod_add_mul_ediv d w
  nlinarith

/-- The number of occupied buckets is bounded by the product of the numbers
of occupied windows and occupied residue classes. -/
theorem intervalResidueBucket_card_le (A : Finset ℤ) (d w : ℤ) :
    (A.image (intervalResidueBucket d w)).card ≤
      (A.image (fun p => p/d)).card * (A.image (fun p => p%w)).card := by
  have hsub : A.image (intervalResidueBucket d w) ⊆
      (A.image (fun p => p/d)).product (A.image (fun p => p%w)) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    rw [Finset.product_eq_sprod, mem_product]
    exact ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have h := card_le_card hsub
  rw [Finset.product_eq_sprod, Finset.card_product] at h
  exact h

/-- An interval occupies at most the displayed number of integer windows. -/
theorem interval_window_card_le (A : Finset ℤ) (a b d : ℤ) (hd : 0 < d)
    (hab : a ≤ b) (hA : ∀ p ∈ A, a ≤ p ∧ p ≤ b) :
    (((A.image (fun p => p/d)).card : ℕ) : ℤ) ≤ b/d - a/d + 1 := by
  have hsub : A.image (fun p => p/d) ⊆ Icc (a/d) (b/d) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨hpa, hpb⟩ := hA p hp
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv hd hpa, Int.ediv_le_ediv hd hpb⟩
  have hc : ((A.image (fun p => p/d)).card : ℤ) ≤ ((Icc (a/d) (b/d)).card : ℤ) := by
    exact_mod_cast card_le_card hsub
  rw [Int.card_Icc_of_le _ _ (by have := Int.ediv_le_ediv hd hab; omega)] at hc
  linarith

/-- The number of windows meeting an interval is bounded by its length plus
two window widths. This division-free form is convenient for later estimates. -/
theorem interval_window_count_mul_le (a b d : ℤ) (hd : 0 < d) :
    (b/d-a/d+1) * d ≤ (b-a) + 2*d := by
  have ha0 := Int.emod_nonneg a (ne_of_gt hd)
  have hb0 := Int.emod_nonneg b (ne_of_gt hd)
  have had := Int.emod_lt_of_pos a hd
  have hbd := Int.emod_lt_of_pos b hd
  have ha := Int.emod_add_mul_ediv a d
  have hb := Int.emod_add_mul_ediv b d
  nlinarith

/-- The product of the two finite covering parameters is linear in the
interval length, uniformly in the modulus. -/
theorem bucket_shift_parameter_product_le (a b d : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) ≤ d) (hab : a ≤ b) :
    ((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1) ≤
      3 * (b-a+2*d) := by
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by omega
  have hQ : 0 ≤ b/d-a/d+1 := by
    have := Int.ediv_le_ediv hd hab
    omega
  have hT : 0 ≤ 2*(d/w)+1 := by
    have := Int.ediv_nonneg hd.le hwz.le
    omega
  have hphi : (w.totient : ℤ) ≤ w := by exact_mod_cast Nat.totient_le w
  have hshift := shift_multiplier_mul_le d w hwz hwd
  have hphiT : (w.totient : ℤ) * (2*(d/w)+1) ≤ 3*d :=
    (mul_le_mul_of_nonneg_right hphi hT).trans (by simpa [mul_comm] using hshift)
  have hscaled := mul_le_mul_of_nonneg_left hphiT hQ
  have hwindows := interval_window_count_mul_le a b d hd
  nlinarith

/-- If the window and interval length are at most `y`, their parameter
product is at most `9y`. -/
theorem bucket_shift_parameter_product_le_nine (a b d y : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) ≤ d) (hab : a ≤ b)
    (hlen : b-a ≤ y) (hdy : d ≤ y) :
    ((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1) ≤ 9*y := by
  have h := bucket_shift_parameter_product_le a b d w hw hwd hab
  omega

/-- The parameter product retains the important `φ(w)/w` saving. -/
theorem bucket_shift_product_totient_bound (a b d : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) ≤ d) (hab : a ≤ b) :
    (((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1)) * w ≤
      3 * (b-a+2*d) * (w.totient : ℤ) := by
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by omega
  have hQ : 0 ≤ b/d-a/d+1 := by
    have := Int.ediv_le_ediv hd hab
    omega
  have hphi : 0 ≤ (w.totient : ℤ) := by positivity
  have hshift := shift_multiplier_mul_le d w hwz hwd
  have hwindow := interval_window_count_mul_le a b d hd
  have h1 := mul_le_mul_of_nonneg_left hshift (mul_nonneg hQ hphi)
  have h2 := mul_le_mul_of_nonneg_right hwindow (show 0 ≤ 3*(w.totient : ℤ) by positivity)
  nlinarith

/-- With both window and interval length bounded by `y`, the product is at
most `9*y*φ(w)/w` in division-free form. -/
theorem bucket_shift_product_totient_bound_nine (a b d y : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) ≤ d) (hab : a ≤ b)
    (hlen : b-a ≤ y) (hdy : d ≤ y) :
    (((b/d-a/d+1) * (w.totient : ℤ)) * (2*(d/w)+1)) * w ≤
      9*y*(w.totient : ℤ) := by
  have h := bucket_shift_product_totient_bound a b d w hw hwd hab
  have hlen' : 3*(b-a+2*d) ≤ 9*y := by omega
  have hscaled := mul_le_mul_of_nonneg_right hlen' (show 0 ≤ (w.totient : ℤ) by positivity)
  nlinarith

/-- The bucket parameter times the window width is bounded by the interval
length times the modulus. -/
theorem bucket_parameter_mul_le (a b d : ℤ) (w : ℕ)
    (hd : 0 < d) (hab : a ≤ b) :
    ((b/d-a/d+1) * (w.totient : ℤ)) * d ≤
      (b-a+2*d) * (w : ℤ) := by
  have hwindow := interval_window_count_mul_le a b d hd
  have hlen : 0 ≤ b-a+2*d := by omega
  have hphi : (w.totient : ℤ) ≤ w := by exact_mod_cast Nat.totient_le w
  have hfirst := mul_le_mul_of_nonneg_left hwindow (show 0 ≤ (w.totient : ℤ) by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hphi hlen
  nlinarith

/-- A nonempty interval of integer windows and a positive modulus give a
positive bucket parameter. -/
theorem bucket_parameter_pos (a b d : ℤ) (w : ℕ)
    (hd : 0 < d) (hab : a ≤ b) (hw : 0 < w) :
    0 < (b/d-a/d+1) * (w.totient : ℤ) := by
  have hquot := Int.ediv_le_ediv hd hab
  have hQ : 0 < b/d-a/d+1 := by omega
  have hφ : 0 < (w.totient : ℤ) := by exact_mod_cast Nat.totient_pos.mpr hw
  exact mul_pos hQ hφ

/-- If all occupied residues are reduced, their number is at most Euler's
totient. The reduction hypothesis will be discharged for prime sources. -/
theorem occupied_reduced_residue_card_le (A : Finset ℤ) (w : ℕ) (hw : 0 < w)
    (hred : ∀ p ∈ A, w.Coprime ((p % (w : ℤ)).toNat)) :
    (A.image (fun p => p % (w : ℤ))).card ≤ w.totient := by
  let R := (range w).filter (fun r => w.Coprime r)
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hsub : A.image (fun p => p % (w : ℤ)) ⊆ R.image (fun r : ℕ => (r : ℤ)) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hnonneg := Int.emod_nonneg p (ne_of_gt hwz)
    have hlt := Int.emod_lt_of_pos p hwz
    apply mem_image.mpr
    refine ⟨(p % (w : ℤ)).toNat, ?_, Int.toNat_of_nonneg hnonneg⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hred p hp⟩
    have hcast : (((p % (w : ℤ)).toNat : ℕ) : ℤ) < (w : ℤ) := by
      rwa [Int.toNat_of_nonneg hnonneg]
    exact_mod_cast hcast
  calc
    _ ≤ (R.image (fun r : ℕ => (r : ℤ))).card := card_le_card hsub
    _ ≤ R.card := card_image_le
    _ = w.totient := by rfl

/-- A prime larger than a positive modulus has reduced residue modulo it. -/
theorem prime_residue_reduced (p w : ℕ) (hp : p.Prime) (hw : 0 < w) (hwp : w < p) :
    w.Coprime (((p : ℤ) % (w : ℤ)).toNat) := by
  have hcop : w.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hw hwp)).symm
  have hmod : w.Coprime (p % w) := by
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  simpa only [← Int.natCast_emod, Int.toNat_natCast] using hmod

/-- Prime sources strictly above the modulus occupy at most `φ(w)` residue
classes. The assertion is uniform over arbitrary finite subsets of sources. -/
theorem prime_occupied_residue_card_le (P : Finset ℕ) (w : ℕ) (hw : 0 < w)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, w < p) :
    ((P.image (fun p : ℕ => (p : ℤ))).image (fun p => p % (w : ℤ))).card ≤ w.totient := by
  apply occupied_reduced_residue_card_le _ w hw
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  exact prime_residue_reduced q w (hprime q hq) hw (hlarge q hq)

/-- A shift counted inside a subset of block primes gives at least as many
in-block covered sources in that subset. -/
theorem shiftSources_le_inBlockCoverage (P : Finset ℕ) (X Y : ℝ) (h : ℤ)
    (hP : P ⊆ primesInBlock X Y) :
    (shiftSources (P.image (fun p : ℕ => (p : ℤ))) h).card ≤
      (P ∩ coveredPrimesInBlock X Y {h}).card := by
  classical
  have hsub : shiftSources (P.image (fun p : ℕ => (p : ℤ))) h ⊆
      (P ∩ coveredPrimesInBlock X Y {h}).image (fun p : ℕ => (p : ℤ)) := by
    intro x hx
    obtain ⟨hxp, hxq⟩ := mem_filter.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hxp
    obtain ⟨q, hq, hqeq⟩ := mem_image.mp hxq
    apply mem_image.mpr
    refine ⟨p, mem_inter.mpr ⟨hp, ?_⟩, rfl⟩
    apply mem_filter.mpr
    refine ⟨hP hp, h, by simp, q, hP hq, ?_⟩
    exact hqeq.symm
  exact (card_le_card hsub).trans card_image_le

/-- The candidate shifts are admissible at any real radius at least `d`. -/
theorem intervalResidueShifts_admissible (d w : ℤ) (D : ℝ) (hD : (d : ℝ) ≤ D) :
    AdmissibleShifts D (intervalResidueShifts d w) := by
  intro h hh
  obtain ⟨hrange, hnz, _⟩ := mem_filter.mp hh
  obtain ⟨hl, hu⟩ := mem_Icc.mp hrange
  have habs : |h| ≤ d := by rw [abs_le]; constructor <;> omega
  refine ⟨hnz, ?_⟩
  have hcast : (|h| : ℝ) ≤ (d : ℝ) := by exact_mod_cast habs
  simpa only [Int.cast_abs] using hcast.trans hD

/-- The abstract pair-count lemma for these concrete buckets and shifts. -/
theorem exists_frequent_interval_residue_shift (A : Finset ℤ) (d w : ℤ)
    (hw : 0 < w) (hwd : w < d) :
    ∃ h ∈ intervalResidueShifts d w, A.card ^ 2 ≤
      (A.image (intervalResidueBucket d w)).card *
        (A.card + (intervalResidueShifts d w).card * (shiftSources A h).card) := by
  apply exists_frequent_shift_from_buckets A (intervalResidueShifts d w)
    (intervalResidueBucket d w) (intervalResidueShifts_nonempty d w hw hwd)
  intro p hp q hq heq hpq
  exact same_bucket_difference_mem d w p q (by omega) heq hpq

/-- A concrete one-shift bound for prime sources in an integer interval.
All constants are finite and explicit; the asymptotic choice of parameters and
connection to the greedy prime-covering theorem are separate steps. -/
theorem prime_interval_residue_shift_bound (P : Finset ℕ) (a b d : ℤ) (w : ℕ)
    (hw : 0 < w) (hwd : (w : ℤ) < d) (hab : a ≤ b)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, w < p)
    (hinterval : ∀ p ∈ P, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b) :
    ∃ h ∈ intervalResidueShifts d w,
      (P.card : ℤ)^2 ≤ (b/d - a/d + 1) * (w.totient : ℤ) *
        ((P.card : ℤ) + (2*(d/w)+1) *
          ((shiftSources (P.image (fun p : ℕ => (p : ℤ))) h).card : ℤ)) := by
  let A := P.image (fun p : ℕ => (p : ℤ))
  have hA : A.card = P.card := by
    apply card_image_of_injective
    exact Int.ofNat_injective
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by omega
  have hAinterval : ∀ p ∈ A, a ≤ p ∧ p ≤ b := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hinterval q hq
  obtain ⟨h, hh, hfreq⟩ := exists_frequent_interval_residue_shift A d w hwz hwd
  refine ⟨h, hh, ?_⟩
  have hwindow := interval_window_card_le A a b d hd hab hAinterval
  have hQ : 0 ≤ b/d-a/d+1 := le_trans (by positivity) hwindow
  have hres : ((A.image (fun p => p % (w : ℤ))).card : ℤ) ≤ (w.totient : ℤ) := by
    exact_mod_cast prime_occupied_residue_card_le P w hw hprime hlarge
  have hprod : ((A.image (intervalResidueBucket d w)).card : ℤ) ≤
      ((A.image (fun p => p/d)).card : ℤ) * ((A.image (fun p => p%(w : ℤ))).card : ℤ) := by
    exact_mod_cast intervalResidueBucket_card_le A d w
  have hB : ((A.image (intervalResidueBucket d w)).card : ℤ) ≤
      (b/d-a/d+1) * (w.totient : ℤ) := by
    have hm := mul_le_mul hwindow hres (by positivity : 0 ≤ ((A.image (fun p => p%(w : ℤ))).card : ℤ))
      hQ
    exact hprod.trans hm
  have hJ := intervalResidueShifts_card_le d w hwz hwd
  have hpair : (A.card : ℤ)^2 ≤ ((A.image (intervalResidueBucket d w)).card : ℤ) *
      ((A.card : ℤ) + ((intervalResidueShifts d w).card : ℤ) * ((shiftSources A h).card : ℤ)) := by
    exact_mod_cast hfreq
  have hgain : (A.card : ℤ) + ((intervalResidueShifts d w).card : ℤ) * ((shiftSources A h).card : ℤ) ≤
      (A.card : ℤ) + (2*(d/w)+1) * ((shiftSources A h).card : ℤ) := by
    gcongr
  have hbound := mul_le_mul hB hgain (by positivity : 0 ≤ (A.card : ℤ) +
    ((intervalResidueShifts d w).card : ℤ) * ((shiftSources A h).card : ℤ))
    (mul_nonneg hQ (by positivity))
  rw [hA] at hpair hbound
  exact hpair.trans hbound

/-- The finite pair bound expressed directly as gain in in-block prime
coverage, ready for the greedy covering lemma. -/
theorem prime_interval_residue_coverage_bound (P : Finset ℕ) (X Y : ℝ)
    (a b d : ℤ) (w : ℕ) (hw : 0 < w) (hwd : (w : ℤ) < d) (hab : a ≤ b)
    (hP : P ⊆ primesInBlock X Y)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, w < p)
    (hinterval : ∀ p ∈ P, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b) :
    ∃ h ∈ intervalResidueShifts d w,
      (P.card : ℤ)^2 ≤ (b/d-a/d+1) * (w.totient : ℤ) *
        ((P.card : ℤ) + (2*(d/w)+1) *
          ((P ∩ coveredPrimesInBlock X Y {h}).card : ℤ)) := by
  obtain ⟨h, hh, hbound⟩ := prime_interval_residue_shift_bound P a b d w
    hw hwd hab hprime hlarge hinterval
  refine ⟨h, hh, ?_⟩
  have hs : ((shiftSources (P.image (fun p : ℕ => (p : ℤ))) h).card : ℤ) ≤
      ((P ∩ coveredPrimesInBlock X Y {h}).card : ℤ) := by
    exact_mod_cast shiftSources_le_inBlockCoverage P X Y h hP
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 ≤ d := by omega
  have hdiv : 0 ≤ d / (w : ℤ) := Int.ediv_nonneg hd hwz.le
  have hQ : 0 ≤ b/d-a/d+1 := by
    have hq := Int.ediv_le_ediv (show 0 < d by omega) hab
    omega
  have hcoef : 0 ≤ (b/d-a/d+1) * (w.totient : ℤ) := mul_nonneg hQ (by positivity)
  have hg := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(d/w)+1 by omega)
  have houter := mul_le_mul_of_nonneg_left (add_le_add_left hg (P.card : ℤ)) hcoef
  nlinarith [houter]

end PrimeShifts
