module
public import PrimeShifts.Definitions
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Prime counts in a block

The exact counting identity connects the prime-supply hypothesis to a
prime-number-theorem estimate at the two real endpoints.
-/

namespace PrimeShifts

/-- A nonnegative-length block contains the difference of the prime counts at
its two floored endpoints. -/
theorem card_primesInBlock (X Y : ℝ) (hY : 0 ≤ Y) :
    (primesInBlock X Y).card =
      Nat.primeCounting ⌊X + Y⌋₊ - Nat.primeCounting ⌊X⌋₊ := by
  classical
  have hfloor : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ :=
    Nat.floor_mono (le_add_of_nonneg_right hY)
  have hsubset : Nat.primesLE ⌊X⌋₊ ⊆ Nat.primesLE ⌊X + Y⌋₊ := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hfloor, hp.2⟩
  have hdiff : Nat.primesLE ⌊X + Y⌋₊ \ Nat.primesLE ⌊X⌋₊ = primesInBlock X Y := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, primesInBlock,
      Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpmax, hpprime⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun hpmin => hnot ⟨hpmin, hpprime⟩), hpmax⟩, hpprime⟩
    · rintro ⟨⟨hpmin, hpmax⟩, hpprime⟩
      exact ⟨⟨hpmax, hpprime⟩, fun hp => (not_le_of_gt hpmin) hp.1⟩
  rw [← hdiff, Finset.card_sdiff_of_subset hsubset,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- A lower estimate for the difference of real-endpoint prime counts gives
the dyadic supply required by the covering theorem. -/
theorem dyadicSupply_of_primeCounting_difference
    (hcounts : ∀ᶠ X : ℝ in Filter.atTop,
      (1 / 2 : ℝ) * (X / Real.log X) ≤
        (Nat.primeCounting ⌊X + X⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) :
    ShortIntervalPrimeSupply 1 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hcounts, Filter.eventually_ge_atTop (0 : ℝ)] with X hX hnonneg
  have hfloor : ⌊X⌋₊ ≤ ⌊X + X⌋₊ :=
    Nat.floor_mono (le_add_of_nonneg_right hnonneg)
  have hpi := Nat.monotone_primeCounting hfloor
  rw [Real.rpow_one, card_primesInBlock X X hnonneg, Nat.cast_sub hpi]
  exact hX

/-- The usual real-cutoff PNT ratio implies the dyadic prime supply.
The asymptotic input is displayed so that the upstream PNT proof can be
connected without changing the target. -/
theorem dyadicSupply_of_pnt
    (hpnt : Filter.Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1)) : ShortIntervalPrimeSupply 1 := by
  have hnear : ∀ᶠ x : ℝ in Filter.atTop,
      (19 / 20 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 21 / 20 := by
    exact (hpnt.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))
  have hdouble : Filter.Tendsto (fun x : ℝ => x + x) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono' Filter.atTop _ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    change x ≤ x + x
    linarith
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop,
      1 < x ∧ 20 * Real.log 2 ≤ Real.log x := by
    exact (Filter.eventually_gt_atTop (1 : ℝ)).and
      (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (20 * Real.log 2)))
  apply dyadicSupply_of_primeCounting_difference
  filter_upwards [hnear, hdouble.eventually hnear, hlarge] with x hx hx2 hxlarge
  have hxpos : 0 < x := by linarith [hxlarge.1]
  have hlog : 0 < Real.log x := Real.log_pos hxlarge.1
  have hlog2 : 0 < Real.log (x + x) := Real.log_pos (by linarith [hxlarge.1])
  have hmain : 0 < x / Real.log x := div_pos hxpos hlog
  have hmain2 : 0 < (x + x) / Real.log (x + x) := div_pos (by linarith) hlog2
  have hlogbound : Real.log (x + x) ≤ (21 / 20 : ℝ) * Real.log x := by
    rw [show x + x = 2 * x by ring, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (ne_of_gt hxpos)]
    linarith [hxlarge.2]
  have hmainbound : (40 / 21 : ℝ) * (x / Real.log x) ≤
      (x + x) / Real.log (x + x) := by
    apply (le_div_iff₀ hlog2).2
    field_simp
    have hlogbound' : Real.log (x * (1 + 1)) ≤
        (21 / 20 : ℝ) * Real.log x := by
      simpa only [mul_add, mul_one] using hlogbound
    norm_num at hlogbound' ⊢
    nlinarith
  have hupper : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (21 / 20 : ℝ) * (x / Real.log x) :=
    le_of_lt ((div_lt_iff₀ hmain).mp hx.2)
  have hlower : (19 / 20 : ℝ) * ((x + x) / Real.log (x + x)) ≤
      (Nat.primeCounting ⌊x + x⌋₊ : ℝ) :=
    le_of_lt ((lt_div_iff₀ hmain2).mp hx2.1)
  nlinarith

end PrimeShifts
