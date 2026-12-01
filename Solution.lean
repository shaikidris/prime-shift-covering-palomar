module
public import PNTFullAssembly
public import PNTSharpBudgetLimit
@[expose] public section

/-!
# Solution surface for prime-shift covering in short and dyadic intervals

Supplies the three Theorem 1 declarations selected by `comparator.json` with identical statement
types to `Challenge.lean`, reducing them to the checked stable proof assembly.
-/

namespace PrimeShifts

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
            (H.card : ℝ) ≤ C₂ * scale) :=
  minShiftCover_shortInterval_order_stable θ c hθ₁ hθ₂ hc₀ hc₁ hP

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
            (H.card : ℝ) ≤ C₂ * scale) :=
  minShiftCover_dyadic_order_stable c hc₀ hc₁

/-- The explicit in-block partial-cover upper-bound coefficient under quantitative prime supply. -/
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
          Real.log X / Real.log (Real.log (D X / Real.log X)) :=
  _root_.sharp_prime_fraction_coefficient θ c lam η D hθ hθ1 hc0 hc1 hlam hη hquant hupper hD

end PrimeShifts

#print axioms PrimeShifts.minShiftCover_shortInterval_order
#print axioms PrimeShifts.minShiftCover_dyadic_order
#print axioms PrimeShifts.minShiftCover_sharp_fraction
