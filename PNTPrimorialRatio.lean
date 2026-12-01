module
public import PrimeShifts.PrimorialRatio
public import PrimeNumberTheoremAnd.IEANTN.Mertens
@[expose] public section
open Finset Nat Real PrimeShifts Filter Asymptotics

/-! The primorial totient ratio from the pinned PNT+ third Mertens theorem. -/

/-- The exact PNT+ Mertens expression for the primorial totient ratio. -/
theorem primorial_totient_div_mertens (x : ℝ) (hx : 1 < x) :
    ((primorial ⌊x⌋₊).totient : ℝ) / (primorial ⌊x⌋₊ : ℝ) =
      exp (-eulerMascheroniConstant) * exp (Mertens.E₃ x) / log x := by
  rw [primorial_totient_div, ← Mertens.prod_one_minus_div_prime_eq hx]
  congr 1
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.pos, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩

/-- Mertens' third theorem for the primorial totient ratio. -/
theorem primorial_totient_ratio_asymptotic :
    (fun x : ℝ => ((primorial ⌊x⌋₊).totient : ℝ) / (primorial ⌊x⌋₊ : ℝ))
      ~[atTop] (fun x => exp (-eulerMascheroniConstant) / log x) := by
  apply Mertens.E₃.bound''.congr_left
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primorial_totient_div]
  congr 1
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.pos, hle⟩, hp⟩

/-- The reciprocal primorial ratio has the logarithmic growth used in the
upper-bound construction. -/
theorem primorial_over_totient_asymptotic :
    (fun x : ℝ => (primorial ⌊x⌋₊ : ℝ) / ((primorial ⌊x⌋₊).totient : ℝ))
      ~[atTop] (fun x => exp eulerMascheroniConstant * log x) := by
  have h := primorial_totient_ratio_asymptotic.inv
  convert h using 1 <;> funext x <;>
    simp only [Pi.inv_apply, inv_div, Real.exp_neg, div_inv_eq_mul, mul_comm]

/-- An explicit eventual upper bound in the form used by the finite criterion. -/
theorem primorial_totient_ratio_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ((primorial ⌊x⌋₊).totient : ℝ) / (primorial ⌊x⌋₊ : ℝ) ≤ K / log x := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  let M : ℝ := |C| + 1
  let K : ℝ := exp (-eulerMascheroniConstant) * exp M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCM : C ≤ M := by dsimp [M]; linarith [le_abs_self C]
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog
  have hlogpos : 0 < log x := by linarith
  have hdiv : C / log x ≤ M := by
    have h1 : C / log x ≤ M / log x := div_le_div_of_nonneg_right hCM hlogpos.le
    exact h1.trans (div_le_self hM hlog)
  have hE : Mertens.E₃ x ≤ M := (le_abs_self _).trans ((hC x hx).trans hdiv)
  rw [primorial_totient_div_mertens x (by linarith)]
  dsimp [K]
  apply div_le_div_of_nonneg_right _ hlogpos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le

/-- The conservative cutoff realizes the required reciprocal
double-logarithmic totient bound. -/
theorem primorial_cutoff_totient_ratio_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ in atTop,
      let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
      ((primorial n).totient : ℝ) / (primorial n : ℝ) ≤ K / Real.log (Real.log u) := by
  obtain ⟨K, hK, hupper⟩ := primorial_totient_ratio_upper
  refine ⟨2*K, by positivity, ?_⟩
  have hdouble := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [primorial_log_cutoff_tendsto.eventually hupper,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 * Real.log 4)),
    hdouble.eventually (eventually_ge_atTop (max (2 * Real.log (8 * Real.log 4)) 1))] with
    u hratio hu hlarge
  change max (2 * Real.log (8 * Real.log 4)) 1 ≤ Real.log (Real.log u) at hlarge
  let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
  have hloglog : 0 < Real.log (Real.log u) := by
    have := le_max_right (2 * Real.log (8 * Real.log 4)) (1 : ℝ)
    linarith
  have hlarge' : 2 * Real.log (8 * Real.log 4) ≤ Real.log (Real.log u) := by
    exact (le_max_left _ _).trans hlarge
  have hcut := primorial_log_cutoff_log_lower u hu hlarge'
  have hhalf : 0 < Real.log (Real.log u) / 2 := by positivity
  have hbound : ((primorial n).totient : ℝ) / (primorial n : ℝ) ≤ K / Real.log n := by
    simpa only [Nat.floor_natCast] using hratio
  have hcompare : K / Real.log n ≤ K / (Real.log (Real.log u) / 2) :=
    div_le_div_of_nonneg_left hK.le hhalf hcut
  have heq : K / (Real.log (Real.log u) / 2) = (2*K) / Real.log (Real.log u) := by ring
  exact hbound.trans (hcompare.trans_eq heq)

#print axioms primorial_totient_div_mertens
#print axioms primorial_totient_ratio_asymptotic
#print axioms primorial_over_totient_asymptotic
#print axioms primorial_totient_ratio_upper
#print axioms primorial_cutoff_totient_ratio_upper
