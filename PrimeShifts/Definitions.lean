module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section

/-!
# Shared Challenge definitions for prime-shift covering

These Mathlib-only definitions are duplicated verbatim in `Challenge.lean` and selected by
`comparator.json` to establish statement identity between `Challenge` and `Solution`.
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

end PrimeShifts
