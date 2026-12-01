module
public import PrimeShifts.ChosenModulus
@[expose] public section

/-! The upper-bound assembly with the chosen-primorial totient estimate explicit. -/

namespace PrimeShifts
open Filter Nat

/-- The sole remaining analytic input for the upper-bound branch in rc3. -/
def ChosenPrimorialTotientBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ → ℝ,
    Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
    ∀ᶠ X : ℝ in atTop,
      let u := (⌊D X⌋₊ : ℝ) / Real.log X
      let n := ⌊Real.log u / (4 * Real.log 4)⌋₊
      let w := primorial n
      (w.totient : ℝ) / w ≤ K / Real.log (Real.log (D X / Real.log X))

/-- The complete upper bound, conditional only on the paper's prime-supply
hypothesis and the explicit chosen-primorial totient input. -/
theorem upper_bound_with_chosen_totient
    (θ c : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : c < 1)
    (hP : ShortIntervalPrimeSupply θ) (hTot : ChosenPrimorialTotientBound) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in atTop, D X ≤ X ^ θ) →
        Tendsto (fun X : ℝ => D X / Real.log X) atTop atTop →
        ∀ᶠ X : ℝ in atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧ 0 < scale ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  obtain ⟨c₀, hc₀, hcount⟩ := hP
  obtain ⟨K, hK, htot⟩ := hTot
  let lam : ℝ := c₀/2
  let C₂ : ℝ := 1 + (72*K)/((1-c)^2*lam)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₂, hC₂, ?_⟩
  intro D hupper hratio
  have hmod := chosen_modulus_fits_eventually θ c lam D hθ1 hc hlam hupper hratio
  have hrad := admissible_radius_eventually θ D hθ1 hupper hratio
  have hround := greedy_rounding_scale_eventually θ c lam hθ hc hlam
  have hpow := tendsto_rpow_atTop hθ
  filter_upwards [hmod, hrad, hround, hcount, htot D hratio,
    hpow.eventually (eventually_ge_atTop (1 : ℝ))] with X hmod hrad hround hcount htot hY
  obtain ⟨hX2, hlog, hD2, hDX, hDX', hratio1, hlograt, hdoublelog⟩ := hrad
  let Y : ℝ := X^θ
  let a : ℤ := (⌊X⌋₊ : ℤ)
  let b : ℤ := (⌊X+Y⌋₊ : ℤ)
  let d : ℤ := (⌊D X⌋₊ : ℤ)
  let y : ℤ := (naturalBlockLength X Y : ℤ)
  let u : ℝ := (⌊D X⌋₊ : ℝ) / Real.log X
  let n : ℕ := ⌊Real.log u / (4 * Real.log 4)⌋₊
  let w : ℕ := primorial n
  let g : ℝ := Real.log (Real.log (D X / Real.log X))
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := by dsimp [Y]; exact Real.rpow_pos_of_pos hXpos θ
  have hw2 : 2 ≤ w := hmod.1
  have hwd_nat : w < ⌊D X⌋₊ := hmod.2.1
  have hwd : (w : ℤ) < d := by dsimp [d]; exact_mod_cast hwd_nat
  have hwX : w ≤ ⌊X⌋₊ := hmod.2.2.1
  have hsmall : 12*Real.log X*w ≤ (1-c)^2*lam*d := by exact_mod_cast hmod.2.2.2
  have hD0 : 0 ≤ D X := by linarith
  have hdD : (d : ℝ) ≤ D X := by dsimp [d]; exact_mod_cast Nat.floor_le hD0
  have hends := prime_block_integer_endpoints X Y hYpos.le
  have hab : a ≤ b := hends.1
  have hmono : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith [hYpos])
  have hy : b-a = y := by
    dsimp [a, b, y, naturalBlockLength]
    rw [Nat.cast_sub hmono]
  have hdy : d ≤ y := by
    dsimp [d, y]
    exact_mod_cast floor_radius_le_block_length X Y (D X) (by linarith) hYpos.le hDX
  have hN : 0 < (primesInBlock X Y).card := by
    have hcount' : 0 < ((primesInBlock X Y).card : ℝ) := by
      have hh : 0 < c₀ * (Y / Real.log X) := by positivity
      exact hh.trans_le hcount
    exact_mod_cast hcount'
  have hg : 0 < g := by
    have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [g]
    linarith
  have hgL : g ≤ Real.log X := loglog_radius_ratio_le_log X (D X) (by linarith) hlog hDX' hratio1
  have hsupply : lam * (y : ℝ) ≤ ((primesInBlock X Y).card : ℝ) * Real.log X := by
    simpa only [lam, y, Int.cast_natCast] using prime_supply_integer_length X Y c₀ (by linarith) hY hc₀ hL hcount
  have hB : 0 < (b/d-a/d+1) * (w.totient : ℤ) :=
    bucket_parameter_pos a b d w (by omega) hab (by omega)
  have hscale : 72*(Real.log X)^2 ≤ ((1-c)*lam)^2*(y : ℝ) := by
    simpa only [y, Int.cast_natCast] using hround
  have hmodlarge : ∀ p ∈ primesInBlock X Y, w < p := prime_block_above_modulus X Y w hwX
  have hinterval : ∀ p ∈ primesInBlock X Y, a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b := hends.2
  have hratio' : (w.totient : ℝ) / w ≤ K/g := htot
  obtain ⟨H, hH, hcover, hsize⟩ := finite_fraction_cover_from_scale_selected_threshold
    X Y (D X) c (Real.log X) lam K g a b d y w (by omega) hwd hdD hab
    (by rw [hy]) hdy hmodlarge hinterval hB hN hc hL hlam hK.le hg hgL hsupply hsmall hscale hratio'
  refine ⟨hN, hg, div_pos hL hg, H, hH, hcover, ?_⟩
  exact hsize

end PrimeShifts
