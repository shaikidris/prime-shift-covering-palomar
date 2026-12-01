module
public import PrimeShifts.PrimeCount
public import PrimeNumberTheoremAnd.Consequences
@[expose] public section

/-!
# Dyadic prime supply from the prime number theorem

The dyadic supply is derived from the prime number theorem in pinned PNT+.
-/

open Filter Asymptotics

/-- The prime-number theorem supplies the dyadic prime population required by
the covering theorem. -/
theorem PrimeShifts.dyadicSupply_from_upstreamPNT : PrimeShifts.ShortIntervalPrimeSupply 1 := by
  apply PrimeShifts.dyadicSupply_of_pnt
  apply (isEquivalent_iff_tendsto_one ?_).mp pi_alt'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (Real.log_pos hx))
