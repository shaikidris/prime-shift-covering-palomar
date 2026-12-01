module
public import PrimeShifts.DenominatorEulerProduct
public import PrimeShifts.DenominatorSplitFibers
@[expose] public section

/-! A shift-uniform logarithmic lower bound for the Selberg denominator. -/

namespace PrimeShifts
open Finset

/-- The two-shift Selberg denominator dominates the squared-logarithm bound. -/
theorem denominator_log_square (A B m k z z₀ : ℕ) (hk : Even k)
    (hk0 : k ≠ 0) (hm0 : m ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    (Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k) ≤
      selbergDenom (pairBoundingSieve A B k z hk) z₀ := by
  apply denominator_from_radical_fibers A B m k z z₀ (m^2) hk hk0 hm hz
  intro d hd
  have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hd0 : d ≠ 0 := by
    intro hd0
    subst d
    exact (primorial_pos z).ne' (by simpa using hdiv)
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdiv (_root_.squarefree_primorial z)
  have hf := radical_fiber_enlargement m k d hd0
  rw [enlarged_sum_eq_divisor_sum d (m^2) k] at hf
  rw [divisor_euler_identity d (m^2) k hsq (pow_ne_zero _ hm0)] at hf
  exact hf

end PrimeShifts
