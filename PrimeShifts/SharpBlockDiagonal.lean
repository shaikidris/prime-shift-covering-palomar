module
public import PrimeShifts.SharpDiagonal
public import PrimeShifts.SharpThreshold
public import PrimeShifts.BlockParameters
@[expose] public section

/-! The sharp diagonal criterion for actual real-endpoint prime blocks. -/

namespace PrimeShifts
open Filter Finset
open scoped Topology

/-- Integer endpoints for the half-open block `(X, X+Y]`. -/
noncomputable def sharpBlockStart (X : ℝ) : ℤ := (⌊X⌋₊ : ℤ)
noncomputable def sharpBlockEnd (X Y : ℝ) : ℤ := (⌊X + Y⌋₊ : ℤ) + 1

theorem sharp_block_primes_inside (X Y : ℝ) (hY : 0 ≤ Y) :
    ∀ p ∈ primesInBlock X Y, sharpBlockStart X ≤ (p : ℤ) ∧ (p : ℤ) < sharpBlockEnd X Y := by
  have h := (prime_block_integer_endpoints X Y hY).2
  intro p hp
  obtain ⟨hl, hu⟩ := h p hp
  dsimp [sharpBlockStart, sharpBlockEnd]
  omega

/-- The common support of all integer moving windows has at most `3Y`
positions when the block is at least two units long and `d ≤ Y`. -/
theorem sharp_block_window_support_bound (X Y : ℝ) (d : ℕ)
    (hX : 0 ≤ X) (hY : 2 ≤ Y) (hdY : (d : ℝ) ≤ Y) :
    ((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) ≤ 3 * Y := by
  have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
  have hab : sharpBlockStart X ≤ sharpBlockEnd X Y := by
    dsimp [sharpBlockStart, sharpBlockEnd]
    exact_mod_cast (show ⌊X⌋₊ ≤ ⌊X + Y⌋₊ + 1 by omega)
  have hcard := moving_window_support_card (sharpBlockStart X) (sharpBlockEnd X Y) d hab
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcard
  dsimp [sharpBlockStart, sharpBlockEnd] at hreal
  push_cast at hreal
  have hx := Nat.lt_floor_add_one X
  have hxy := Nat.floor_le (show 0 ≤ X + Y by linarith)
  dsimp [sharpBlockStart, sharpBlockEnd]
  nlinarith

/-- The window support times the totient is bounded by `3Yw`. -/
theorem sharp_block_window_geometry (X Y : ℝ) (d w : ℕ)
    (hX : 0 ≤ X) (hY : 2 ≤ Y) (hdY : (d : ℝ) ≤ Y) :
    ((Ico (sharpBlockStart X) (sharpBlockEnd X Y + (d : ℤ))).card : ℝ) * w.totient ≤
      3 * Y * w := by
  have hs := sharp_block_window_support_bound X Y d hX hY hdY
  have hφ : (w.totient : ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
  have h1 := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ w.totient by positivity)
  have h2 := mul_le_mul_of_nonneg_left hφ (show (0 : ℝ) ≤ 3 * Y by linarith)
  linarith

/-- The actual rounded prime-block threshold satisfies the diagonal bound
for every fixed positive error, assuming the stated prime supply and window
scales. -/
theorem sharp_block_diagonal_eventually {α : Type*} {l : Filter α}
    (X Y L : α → ℝ) (d : α → ℕ) (c lam ε : ℝ)
    (hc : c < 1) (hlam : 0 < lam) (hε : 0 < ε)
    (hN : Tendsto (fun x => ((primesInBlock (X x) (Y x)).card : ℝ)) l atTop)
    (hdiv : Tendsto (fun x => (d x : ℝ) / L x) l atTop)
    (hL : ∀ᶠ x in l, 0 < L x)
    (hblock : ∀ᶠ x in l, 0 ≤ X x ∧ 2 ≤ Y x ∧ (d x : ℝ) ≤ Y x ∧
      lam * Y x ≤ ((primesInBlock (X x) (Y x)).card : ℝ) * L x) :
    ∀ᶠ x in l,
      ((Ico (sharpBlockStart (X x))
        (sharpBlockEnd (X x) (Y x) + (d x : ℤ))).card : ℝ) *
        ((sharpWindowPrimorial (d x) (L x)).totient : ℝ) ≤
      ε * (d x : ℝ) *
        (⌊(1 - c) * ((primesInBlock (X x) (Y x)).card : ℝ)⌋₊ : ℝ) := by
  let N : α → ℝ := fun x => ((primesInBlock (X x) (Y x)).card : ℝ)
  let T : α → ℝ := fun x => (⌊(1 - c) * N x⌋₊ : ℝ)
  let dr : α → ℝ := fun x => d x
  let C : α → ℝ := fun x =>
    ((Ico (sharpBlockStart (X x)) (sharpBlockEnd (X x) (Y x) + (d x : ℤ))).card : ℝ) *
      ((sharpWindowPrimorial (d x) (L x)).totient : ℝ)
  let ρ : ℝ := (1 - c) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρlt : ρ < 1 - c := by dsimp [ρ]; linarith
  have hratio := sharp_threshold_fraction_tendsto N c hc hN
  have hthreshold : ∀ᶠ x in l, ρ * N x ≤ T x := by
    filter_upwards [hratio.eventually (lt_mem_nhds hρlt),
      hN.eventually (eventually_gt_atTop (0 : ℝ))] with x hr hn
    change ρ < T x / N x at hr
    exact (le_div_iff₀ hn).mp hr.le
  have hinputs : ∀ᶠ x in l, 0 ≤ N x ∧ 0 ≤ dr x ∧
      C x ≤ 3 * Y x * (sharpWindowPrimorial (dr x) (L x) : ℝ) ∧
      lam * Y x ≤ N x * L x ∧ ρ * N x ≤ T x := by
    filter_upwards [hblock, hthreshold] with x hb ht
    refine ⟨by dsimp [N]; positivity, by dsimp [dr]; positivity, ?_, ?_, ht⟩
    · exact sharp_block_window_geometry (X x) (Y x) (d x)
        (sharpWindowPrimorial (d x) (L x)) hb.1 hb.2.1 hb.2.2.1
    · exact hb.2.2.2
  exact sharp_primorial_diagonal_eventually C Y N L T dr 3 lam ρ ε
    (by norm_num) hlam hρ hε hdiv hL hinputs

/-- The paper's short-interval prime-supply hypothesis forces the number of
block primes to grow without bound for every positive block exponent. -/
theorem prime_supply_block_count_tendsto (θ : ℝ) (hθ : 0 < θ)
    (hsupply : ShortIntervalPrimeSupply θ) :
    Tendsto (fun X : ℝ => ((primesInBlock X (X ^ θ)).card : ℝ)) atTop atTop := by
  obtain ⟨c₀, hc₀, hsup⟩ := hsupply
  apply tendsto_atTop.2
  intro B
  let M : ℝ := max B 1
  let K : ℝ := M / c₀
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B (1 : ℝ)]
  have hK : 0 < K := by dsimp [K]; positivity
  have hpow := log_sq_le_power_eventually θ K hθ hK
  filter_upwards [hsup, hpow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hs hp hl
  have hL : 0 < Real.log X := by linarith
  have hs' := mul_le_mul_of_nonneg_right hs hL.le
  have hcancel : (c₀ * (X ^ θ / Real.log X)) * Real.log X = c₀ * X ^ θ := by field_simp
  rw [hcancel] at hs'
  have hp' := mul_le_mul_of_nonneg_left hp hc₀.le
  have hKdef : c₀ * K = M := by dsimp [K]; field_simp
  rw [← mul_assoc, hKdef] at hp'
  have hML : M * Real.log X ≤ ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X := by
    nlinarith [mul_nonneg hM.le (show 0 ≤ (Real.log X) * (Real.log X - 1) by positivity)]
  have hMN : M ≤ ((primesInBlock X (X ^ θ)).card : ℝ) := le_of_mul_le_mul_right hML hL
  exact (le_max_left B (1 : ℝ)).trans hMN

/-- On power-length prime blocks, the paper's prime-supply hypothesis and
the two window-scale assumptions imply the sharp diagonal condition. -/
theorem sharp_power_block_diagonal_eventually (θ c ε : ℝ) (d : ℝ → ℕ)
    (hθ : 0 < θ) (hc : c < 1) (hε : 0 < ε)
    (hsupply : ShortIntervalPrimeSupply θ)
    (hdiv : Tendsto (fun X : ℝ => (d X : ℝ) / Real.log X) atTop atTop)
    (hdY : ∀ᶠ X : ℝ in atTop, (d X : ℝ) ≤ X ^ θ) :
    ∀ᶠ X : ℝ in atTop,
      ((Ico (sharpBlockStart X) (sharpBlockEnd X (X ^ θ) + (d X : ℤ))).card : ℝ) *
        ((sharpWindowPrimorial (d X) (Real.log X)).totient : ℝ) ≤
      ε * (d X : ℝ) *
        (⌊(1 - c) * ((primesInBlock X (X ^ θ)).card : ℝ)⌋₊ : ℝ) := by
  have hN := prime_supply_block_count_tendsto θ hθ hsupply
  obtain ⟨c₀, hc₀, hsup⟩ := hsupply
  have hL : ∀ᶠ X : ℝ in atTop, 0 < Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have hY := (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 2)
  have hblock : ∀ᶠ X : ℝ in atTop, 0 ≤ X ∧ 2 ≤ X ^ θ ∧ (d X : ℝ) ≤ X ^ θ ∧
      c₀ * X ^ θ ≤ ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hY, hdY, hsup, hL] with X hx hy hd hs hl
    refine ⟨hx, hy, hd, ?_⟩
    have h := mul_le_mul_of_nonneg_right hs hl.le
    have heq : (c₀ * (X ^ θ / Real.log X)) * Real.log X = c₀ * X ^ θ := by field_simp
    rwa [heq] at h
  exact sharp_block_diagonal_eventually id (fun X => X ^ θ) Real.log d c c₀ ε
    hc hc₀ hε hN hdiv hL hblock

end PrimeShifts
