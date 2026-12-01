module
public import Solution
public import Lean.Util.CollectAxioms
@[expose] public section

#print axioms PrimeShifts.primesInBlock
#print axioms PrimeShifts.AdmissibleShifts
#print axioms PrimeShifts.coveredPrimes
#print axioms PrimeShifts.coveredPrimesInBlock
#print axioms PrimeShifts.ShortIntervalPrimeSupply
#print axioms PrimeShifts.minShiftCover_shortInterval_order
#print axioms PrimeShifts.minShiftCover_dyadic_order
#print axioms PrimeShifts.minShiftCover_sharp_fraction

open Lean Elab Command in
run_cmd do
  for root in #[`PrimeShifts.minShiftCover_shortInterval_order,
      `PrimeShifts.minShiftCover_dyadic_order,
      `PrimeShifts.minShiftCover_sharp_fraction] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
