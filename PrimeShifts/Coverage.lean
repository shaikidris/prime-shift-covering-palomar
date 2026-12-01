module
public import PrimeShifts.Definitions
public import Mathlib.Data.Finset.Card
@[expose] public section

/-!
# Finite shift coverage

The union estimate connects the coverage of a signed list to the individual
shift counts used in the prime-pair sieve.
-/

namespace PrimeShifts

/-- Coverage by a list is the union of coverage by its individual signed shifts. -/
theorem coveredPrimes_eq_biUnion (X Y : ℝ) (H : Finset ℤ) :
    coveredPrimes X Y H = H.biUnion (fun h => coveredPrimes X Y {h}) := by
  classical
  ext p
  simp only [coveredPrimes, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h, hh, hpos, hprime⟩
    exact ⟨h, hh, hp, h, rfl, hpos, hprime⟩
  · rintro ⟨h, hh, hp, k, hk, hpos, hprime⟩
    subst k
    exact ⟨hp, h, hh, hpos, hprime⟩

/-- The number of covered primes is at most the sum of the single-shift counts. -/
theorem card_coveredPrimes_le_sum (X Y : ℝ) (H : Finset ℤ) :
    (coveredPrimes X Y H).card ≤ ∑ h ∈ H, (coveredPrimes X Y {h}).card := by
  classical
  rw [coveredPrimes_eq_biUnion]
  exact Finset.card_biUnion_le

end PrimeShifts
