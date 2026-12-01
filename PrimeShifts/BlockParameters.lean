module
public import PrimeShifts.ScaledFiniteCover
public import PrimeShifts.PrimePairRealBlocks
@[expose] public section

/-! Real-block endpoint facts for the scale-form covering theorem. -/

namespace PrimeShifts
open Finset Filter Asymptotics

/-- The floor of the real block length fits in the integer block. -/
theorem floor_le_naturalBlockLength (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ⌊Y⌋₊ ≤ naturalBlockLength X Y := by
  have hsum : ((⌊X⌋₊ + ⌊Y⌋₊ : ℕ) : ℝ) ≤ X+Y := by
    push_cast
    exact add_le_add (Nat.floor_le hX) (Nat.floor_le hY)
  have hfloor : ⌊X⌋₊ + ⌊Y⌋₊ ≤ ⌊X+Y⌋₊ := Nat.le_floor hsum
  unfold naturalBlockLength
  omega

/-- The integer endpoints are ordered, and every block prime lies between them. -/
theorem prime_block_integer_endpoints (X Y : ℝ) (hY : 0 ≤ Y) :
    (⌊X⌋₊ : ℤ) ≤ (⌊X+Y⌋₊ : ℤ) ∧
    ∀ p ∈ primesInBlock X Y, (⌊X⌋₊ : ℤ) ≤ (p : ℤ) ∧ (p : ℤ) ≤ (⌊X+Y⌋₊ : ℤ) := by
  have hmono : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith)
  refine ⟨by exact_mod_cast hmono, ?_⟩
  intro p hp
  have h := (mem_Ioc.mp (mem_filter.mp hp).1)
  constructor
  · exact_mod_cast (show ⌊X⌋₊ ≤ p by omega)
  · exact_mod_cast h.2

/-- A modulus no larger than the left endpoint is smaller than every prime
source in the block. -/
theorem prime_block_above_modulus (X Y : ℝ) (w : ℕ) (hw : w ≤ ⌊X⌋₊) :
    ∀ p ∈ primesInBlock X Y, w < p := by
  intro p hp
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
  omega

/-- Any radius bounded by `Y` gives an integer window no longer than the
integer block. -/
theorem floor_radius_le_block_length (X Y D : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hDY : D ≤ Y) :
    ⌊D⌋₊ ≤ naturalBlockLength X Y :=
  (Nat.floor_mono hDY).trans (floor_le_naturalBlockLength X Y hX hY)

/-- A real prime-supply bound transfers to the integer block length with a
factor of two, uniformly for blocks of length at least one. -/
theorem prime_supply_integer_length (X Y c₀ : ℝ) (hX : 0 ≤ X) (hY : 1 ≤ Y)
    (hc₀ : 0 < c₀) (hlog : 0 < Real.log X)
    (hsupply : c₀ * (Y / Real.log X) ≤ ((primesInBlock X Y).card : ℝ)) :
    (c₀/2) * (naturalBlockLength X Y : ℝ) ≤
      ((primesInBlock X Y).card : ℝ) * Real.log X := by
  have hlen := naturalBlockLength_bounds X Y hX (by linarith)
  have hupper : (naturalBlockLength X Y : ℝ) ≤ 2*Y := by linarith [hlen.2]
  have hs := mul_le_mul_of_nonneg_right hsupply hlog.le
  have heq : (c₀ * (Y / Real.log X)) * Real.log X = c₀*Y := by field_simp
  rw [heq] at hs
  have hh := mul_le_mul_of_nonneg_left hupper (show 0 ≤ c₀/2 by positivity)
  nlinarith

/-- Flooring a radius of at least two retains at least half of the radius. -/
theorem floor_radius_half_le (D : ℝ) (hD : 2 ≤ D) : D/2 ≤ (⌊D⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one D
  linarith

/-- The floor radius keeps at least half of `D / L` for positive `L`. -/
theorem floor_radius_ratio_half_le (D L : ℝ) (hD : 2 ≤ D) (hL : 0 < L) :
    D / (2*L) ≤ (⌊D⌋₊ : ℝ) / L := by
  have h := div_le_div_of_nonneg_right (floor_radius_half_le D hD) hL.le
  convert h using 1 <;> ring

/-- Flooring an admissible radius preserves divergence of its ratio to
`log X`. -/
theorem floor_radius_ratio_tendsto (D : ℝ → ℝ)
    (hD : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    Tendsto (fun X : ℝ => (⌊D X⌋₊ : ℝ) / Real.log X) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hD.eventually (eventually_ge_atTop (max (2*B) 2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hratio hlog
  have hlogpos : 0 < Real.log X := by linarith
  have hratio2 : 2 ≤ D X / Real.log X := (le_max_right _ _).trans hratio
  have hD2 : 2 ≤ D X := by
    have hh := (le_div_iff₀ hlogpos).mp hratio2
    nlinarith
  have hhalf := floor_radius_ratio_half_le (D X) (Real.log X) hD2 hlogpos
  have hB : B ≤ D X / (2 * Real.log X) := by
    have hb := (le_max_left (2*B) (2 : ℝ)).trans hratio
    have heq : D X / (2 * Real.log X) = (D X / Real.log X) / 2 := by ring
    rw [heq]
    linarith
  exact hB.trans hhalf

/-- Halving a sufficiently large positive argument loses at most a factor two
in its double logarithm. -/
theorem loglog_half_lower (u : ℝ) (hu : 0 < u)
    (hlog : 2*Real.log 2 ≤ Real.log u)
    (hdouble : 2*Real.log 2 ≤ Real.log (Real.log u)) :
    Real.log (Real.log u)/2 ≤ Real.log (Real.log (u/2)) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogu : 0 < Real.log u := by linarith
  have hloghalf : Real.log u / 2 ≤ Real.log (u/2) := by
    rw [Real.log_div (ne_of_gt hu) (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hcompare := Real.log_le_log (show 0 < Real.log u / 2 by positivity) hloghalf
  rw [Real.log_div (ne_of_gt hlogu) (by norm_num : (2 : ℝ) ≠ 0)] at hcompare
  linarith

/-- The double logarithm of a floored radius retains at least half the
double logarithm of the unfloored radius under explicit largeness conditions. -/
theorem floor_radius_loglog_lower (D L : ℝ) (hD : 2 ≤ D) (hL : 0 < L)
    (hlog : 2*Real.log 2 ≤ Real.log (D/L))
    (hdouble : 2*Real.log 2 ≤ Real.log (Real.log (D/L))) :
    Real.log (Real.log (D/L))/2 ≤ Real.log (Real.log ((⌊D⌋₊ : ℝ)/L)) := by
  have hratio : 0 < D/L := by positivity
  have hhalf := loglog_half_lower (D/L) hratio hlog hdouble
  have hfloor := floor_radius_ratio_half_le D L hD hL
  have hle : (D/L)/2 ≤ (⌊D⌋₊ : ℝ)/L := by convert hfloor using 1 <;> ring
  have hlogpos : 0 < Real.log ((D/L)/2) := by
    rw [Real.log_div (ne_of_gt hratio) (by norm_num : (2 : ℝ) ≠ 0)]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hinner := Real.log_le_log (show 0 < (D/L)/2 by positivity) hle
  exact hhalf.trans (Real.log_le_log hlogpos hinner)

/-- A modulus satisfying the primorial square bound fits strictly inside the
floored radius and does not exceed the block's left endpoint. -/
theorem modulus_from_square_fits (X D : ℝ) (w : ℕ)
    (hw : 2 ≤ w) (hD : 0 ≤ D) (hDX : D ≤ X) (hlog : 1 ≤ Real.log X)
    (hsq : (w : ℝ)^2 ≤ (⌊D⌋₊ : ℝ) / Real.log X) :
    w < ⌊D⌋₊ ∧ w ≤ ⌊X⌋₊ := by
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hfloor : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD
  have hquot : (⌊D⌋₊ : ℝ) / Real.log X ≤ ⌊D⌋₊ := div_le_self (by positivity) hlog
  have hsq' : (w : ℝ)^2 ≤ (⌊D⌋₊ : ℝ) := hsq.trans hquot
  have hlt : (w : ℝ) < (⌊D⌋₊ : ℝ) := by nlinarith
  have hle : (w : ℝ) ≤ X := by nlinarith
  constructor
  · exact_mod_cast hlt
  · exact Nat.le_floor hle

/-- Every fixed multiple of `log² X` is eventually smaller than `X^θ`
for positive `θ`. -/
theorem log_sq_le_power_eventually (θ A : ℝ) (hθ : 0 < θ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, A*(Real.log X)^2 ≤ X^θ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hθ).bound (inv_pos.mpr hA)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with X hX hX2
  have hXpos : 0 < X := by linarith
  have hpow : 0 ≤ X^θ := (Real.rpow_pos_of_pos hXpos θ).le
  have hraw : |(Real.log X)^2| ≤ A⁻¹ * |X^θ| := by
    simpa only [Real.rpow_two, Real.norm_eq_abs] using hX
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow] at hraw
  have hmul := mul_le_mul_of_nonneg_left hraw hA.le
  have heq : A * (A⁻¹ * X^θ) = X^θ := by field_simp
  rw [heq] at hmul
  exact hmul

/-- The integer block length also dominates every fixed multiple of `log² X`.
The factor two accounts for flooring the real endpoints. -/
theorem log_sq_le_integer_block_eventually (θ A : ℝ) (hθ : 0 < θ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop,
      A*(Real.log X)^2 ≤ (naturalBlockLength X (X^θ) : ℝ) := by
  have h := log_sq_le_power_eventually θ (2*A) hθ (by positivity)
  have hpow := tendsto_rpow_atTop hθ
  filter_upwards [h, eventually_ge_atTop (2 : ℝ),
    hpow.eventually (eventually_ge_atTop (2 : ℝ))] with X hX hX2 hY
  have hbounds := naturalBlockLength_bounds X (X^θ) (by linarith) (by positivity)
  nlinarith [sq_nonneg (Real.log X)]

/-- The scale condition needed for rounding the greedy gain holds on every
sufficiently large power-length block. -/
theorem greedy_rounding_scale_eventually (θ c lam : ℝ)
    (hθ : 0 < θ) (hc : c < 1) (hlam : 0 < lam) :
    ∀ᶠ X : ℝ in atTop,
      72*(Real.log X)^2 ≤ ((1-c)*lam)^2 * (naturalBlockLength X (X^θ) : ℝ) := by
  have hs : 0 < ((1-c)*lam)^2 := sq_pos_of_pos (mul_pos (by linarith) hlam)
  have h := log_sq_le_integer_block_eventually θ (72 / ((1-c)*lam)^2) hθ (by positivity)
  filter_upwards [h] with X hX
  have hm := mul_le_mul_of_nonneg_left hX hs.le
  have heq : ((1-c)*lam)^2 * ((72 / ((1-c)*lam)^2) * (Real.log X)^2) =
      72*(Real.log X)^2 := by field_simp [ne_of_gt (sub_pos.mpr hc), ne_of_gt hlam]
  rw [heq] at hm
  exact hm

/-- For radii no larger than the block base, the double-logarithmic scale is
at most `log X` once `D/log X ≥ 1`. -/
theorem loglog_radius_ratio_le_log (X D : ℝ) (hX : 1 < X)
    (hlog : 1 ≤ Real.log X) (hDX : D ≤ X) (hratio : 1 ≤ D / Real.log X) :
    Real.log (Real.log (D / Real.log X)) ≤ Real.log X := by
  have hlogpos : 0 < Real.log X := by linarith
  have hDpos : 0 < D := by
    have h := (one_le_div hlogpos).mp hratio
    linarith
  have hu : 0 < D / Real.log X := by positivity
  have huX : D / Real.log X ≤ X :=
    (div_le_self hDpos.le hlog).trans hDX
  have hinner := Real.log_le_log hu huX
  have hnonneg : 0 ≤ Real.log (D / Real.log X) := Real.log_nonneg hratio
  exact (Real.log_le_self hnonneg).trans hinner

/-- All basic real-radius side conditions hold eventually for a manuscript
radius function. -/
theorem admissible_radius_eventually (θ : ℝ) (D : ℝ → ℝ) (hθ : θ ≤ 1)
    (hupper : ∀ᶠ X : ℝ in atTop, D X ≤ X^θ)
    (hratio : Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop) :
    ∀ᶠ X : ℝ in atTop,
      2 ≤ X ∧ 1 ≤ Real.log X ∧ 2 ≤ D X ∧ D X ≤ X^θ ∧ D X ≤ X ∧
      1 ≤ D X / Real.log X ∧
      2*Real.log 2 ≤ Real.log (D X / Real.log X) ∧
      2*Real.log 2 ≤ Real.log (Real.log (D X / Real.log X)) := by
  have hlogratio := Real.tendsto_log_atTop.comp hratio
  have hdouble := Real.tendsto_log_atTop.comp hlogratio
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), hupper,
    hratio.eventually (eventually_ge_atTop (2 : ℝ)),
    hlogratio.eventually (eventually_ge_atTop (2*Real.log 2)),
    hdouble.eventually (eventually_ge_atTop (2*Real.log 2))] with X hX hlog hDX hrat hlograt hdoublelog
  have hlogpos : 0 < Real.log X := by linarith
  have hD : 2 ≤ D X := by
    have hh := (le_div_iff₀ hlogpos).mp hrat
    nlinarith
  have hpow : X^θ ≤ X := Real.rpow_le_self_of_one_le (by linarith) hθ
  exact ⟨hX, hlog, hD, hDX, hDX.trans hpow, by linarith, hlograt, hdoublelog⟩

end PrimeShifts
