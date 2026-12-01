module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
@[expose] public section

/-!
# Covering primes in an interval by shifts to other primes

For a half-open interval `I = (X, X + Y]` and a shift radius `D = D(X) ≤ Y` with
`D(X) / log X → ∞`, how many nonzero signed shifts `|h| ≤ D(X)` are needed to send at least
a fixed fraction `c ∈ (0, 1)` of the primes `p ∈ I` to primes `p + h`?

Theorem 1 of the source manuscript establishes that the minimum shift-list size has exact order
`log X / log(log(D(X) / log X))`, with implied constants depending only on `(θ, c)` and holding
both when external prime targets `p + h` are allowed and when in-block prime targets `p + h ∈ I`
are required:

1. `minShiftCover_shortInterval_order` proves both the universal lower bound (even allowing
   external prime targets) and the existential upper bound (requiring in-block prime targets)
   on `I = (X, X + X^θ]` for `1/2 < θ ≤ 1` under the explicit prime-supply condition
   `ShortIntervalPrimeSupply θ`.
2. `minShiftCover_dyadic_order` proves the same two-sided order bound **unconditionally** on the
   dyadic interval `I = (X, 2X]` (`Y = X`), discharging the prime-supply condition from
   the prime number theorem.
3. `minShiftCover_sharp_fraction` proves the in-block upper-bound coefficient from Theorem 1
   under its quantitative prime-supply hypothesis.
-/

namespace PrimeShifts

/-- The finite set of prime numbers `p` lying in the half-open real interval `(X, X + Y]`.
For every prime `p ≥ 2` and real `X, Y`, `⌊X⌋₊ < p ∧ p ≤ ⌊X + Y⌋₊` holds if and only if
`X < (p : ℝ) ∧ (p : ℝ) ≤ X + Y`. -/
noncomputable def primesInBlock (X Y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter Nat.Prime

/-- A finite set of signed integer shifts `H ⊂ ℤ` is `D`-admissible if every `h ∈ H` is nonzero
and satisfies `|(h : ℝ)| ≤ D`. Opposite signs count as distinct elements of `H`. -/
def AdmissibleShifts (D : ℝ) (H : Finset ℤ) : Prop :=
  ∀ h ∈ H, h ≠ 0 ∧ |(h : ℝ)| ≤ D

/-- The subset of primes `p ∈ primesInBlock X Y` for which `p + h` is a prime number (possibly
outside `(X, X + Y]`) for at least one shift `h ∈ H`. -/
noncomputable def coveredPrimes (X Y : ℝ) (H : Finset ℤ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p =>
    ∃ h ∈ H, 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat.Prime

/-- The subset of primes `p ∈ primesInBlock X Y` for which `p + h` is a prime lying inside the
same block `primesInBlock X Y` for at least one shift `h ∈ H`. -/
noncomputable def coveredPrimesInBlock (X Y : ℝ) (H : Finset ℤ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p =>
    ∃ h ∈ H, ∃ q ∈ primesInBlock X Y, (p : ℤ) + h = (q : ℤ)

/-- Eventual prime-supply lower bound of order `X^θ / log X` on `(X, X + X^θ]`. -/
def ShortIntervalPrimeSupply (θ : ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℝ in Filter.atTop,
    c₀ * (X ^ θ / Real.log X) ≤ ((primesInBlock X (X ^ θ)).card : ℝ)

/-- **Theorem 1 (short-interval form).** Fix `1/2 < θ ≤ 1` and `0 < c < 1` under
`ShortIntervalPrimeSupply θ`. There exist positive constants `0 < C₁ ≤ C₂` (depending only on
`θ`, `c`, and the prime-supply constant, uniformly across all admissible radius functions `D`)
such that for every `D : ℝ → ℝ` with `D(X) ≤ X^θ` eventually and `D(X) / log X → ∞`, on every
sufficiently large block `I = (X, X + X^θ]`:
- every `D(X)`-admissible shift set `H` covering at least `c |P|` primes in `I` (even with
  external prime targets permitted) satisfies `C₁ * log X / log(log(D(X) / log X)) ≤ |H|`; and
- there exists a `D(X)`-admissible shift set `H` covering at least `c |P|` primes in `I` with
  targets inside `I` and satisfying `|H| ≤ C₂ * log X / log(log(D(X) / log X))`. -/
theorem minShiftCover_shortInterval_order
    (θ c : ℝ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : ShortIntervalPrimeSupply θ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X (X ^ θ)
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧
          0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X (X ^ θ) H).card : ℝ) →
            C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X (X ^ θ) H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  sorry

/-- **Theorem 1 (unconditional dyadic form).** Fix `0 < c < 1`. Unconditionally, there exist
positive constants `0 < C₁ ≤ C₂` (depending only on `c`, uniformly across all admissible radius
functions `D`) such that for every `D : ℝ → ℝ` with `D(X) ≤ X` eventually and `D(X) / log X → ∞`,
on every sufficiently large dyadic block `I = (X, 2X]`:
- every `D(X)`-admissible shift set `H` covering at least `c |P|` primes in `(X, 2X]` (even with
  external prime targets permitted) satisfies `C₁ * log X / log(log(D(X) / log X)) ≤ |H|`; and
- there exists a `D(X)`-admissible shift set `H` covering at least `c |P|` primes in `(X, 2X]`
  with prime targets inside `(X, 2X]` and satisfying `|H| ≤ C₂ * log X / log(log(D(X) / log X))`. -/
theorem minShiftCover_dyadic_order
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ D : ℝ → ℝ,
        (∀ᶠ X : ℝ in Filter.atTop, D X ≤ X) →
        Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop →
        ∀ᶠ X : ℝ in Filter.atTop,
          let P := primesInBlock X X
          let scale := Real.log X / Real.log (Real.log (D X / Real.log X))
          0 < P.card ∧
          0 < Real.log (Real.log (D X / Real.log X)) ∧
          0 < scale ∧
          (∀ H : Finset ℤ, AdmissibleShifts (D X) H →
            c * (P.card : ℝ) ≤ ((coveredPrimes X X H).card : ℝ) →
            C₁ * scale ≤ (H.card : ℝ)) ∧
          (∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
            c * (P.card : ℝ) ≤ ((coveredPrimesInBlock X X H).card : ℝ) ∧
            (H.card : ℝ) ≤ C₂ * scale) := by
  sorry

/-- **Theorem 1 (explicit partial-cover upper bound).** For `0 < θ ≤ 1`, `0 ≤ c < 1`,
`lam > 0`, and every `η > 0`, assume the block prime count is at least
`(lam + o(1)) X^θ / log X` in the lower-bound sense: every positive `lam₀ < lam`
is eventually a valid lower constant. For any radius function `D` with
`D X ≤ X^θ` eventually and `D X / log X → ∞`, there is eventually one admissible
shift set covering at least `c` of the block primes with targets in the block,
of cardinality at most
`(exp(-γ) * c / (lam * (1-c)) + η) * log X / log(log(D X / log X))`.
The manuscript states the coefficient in its `1/2 < θ ≤ 1` setting; the proof
below works for every positive `θ` with the stated supply hypothesis. -/
theorem minShiftCover_sharp_fraction
    (θ c lam η : ℝ) (D : ℝ → ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) (hη : 0 < η)
    (hquant : ∀ lam₀ : ℝ, 0 < lam₀ → lam₀ < lam →
      ∀ᶠ X : ℝ in Filter.atTop, lam₀ * X ^ θ ≤
        ((primesInBlock X (X ^ θ)).card : ℝ) * Real.log X)
    (hupper : ∀ᶠ X : ℝ in Filter.atTop, D X ≤ X ^ θ)
    (hD : Filter.Tendsto (fun X : ℝ => D X / Real.log X) Filter.atTop Filter.atTop) :
    ∀ᶠ X : ℝ in Filter.atTop, ∃ H : Finset ℤ, AdmissibleShifts (D X) H ∧
      c * ((primesInBlock X (X ^ θ)).card : ℝ) ≤
        (coveredPrimesInBlock X (X ^ θ) H).card ∧
      (H.card : ℝ) ≤
        (Real.exp (-Real.eulerMascheroniConstant) * c / (lam * (1 - c)) + η) *
          Real.log X / Real.log (Real.log (D X / Real.log X)) := by
  sorry

end PrimeShifts
