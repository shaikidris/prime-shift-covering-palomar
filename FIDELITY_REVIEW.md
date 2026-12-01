# Preliminary Theorem 1 fidelity review

This is a local statement comparison with `prime-siblings/DRAFT.md` at
`166b98a838bf548afd9bdbff566603af450bfd3c`. It is not independent human review
and does not re-prove the informal paper.

| Manuscript item | Selected Lean statement | Comparison |
| --- | --- | --- |
| Sources and allowed shifts | `primesInBlock`, `AdmissibleShifts` | Sources are primes in the half-open real block; finite signed integer shifts are nonzero and bounded in absolute value. Opposite signs are separate. |
| Lower-bound coverage | `coveredPrimes` | A source is counted if a shift reaches a nonnegative integer whose natural value is prime, including targets outside the block. |
| Constructive upper-bound coverage | `coveredPrimesInBlock` | A source is counted only when a shifted target is a prime in the same block. |
| Order and range | `minShiftCover_shortInterval_order` | For fixed `1/2 < θ ≤ 1` and `0 < c < 1`, it gives both bounds at the stated `log X / log log(D/log X)` scale, under `ShortIntervalPrimeSupply θ`. It does not discharge the paper's unconditional `θ > 0.520` input. |
| Asymptotic quantifiers | Short-interval and dyadic order roots | Constants are chosen before the radius function `D`; for each admissible `D`, the bounds hold eventually in `X`. This is a functionwise eventual threshold, not a uniform threshold over all `D`. |
| Dyadic case | `minShiftCover_dyadic_order` | Specializes to `Y = X` and discharges the supply condition using PNT. |
| Quantitative coefficient | `minShiftCover_sharp_fraction` | Requires every fixed positive `lam₀ < lam` to be an eventual lower supply constant; yields each fixed `η > 0` slack above `exp(-γ)c/(lam(1-c))`. It does not assume an asymptotic equality for the prime count. Neither the paper nor this statement claims that the displayed coefficient is optimal. |

The manuscript's Riemann-hypothesis supply implication, unconditional
short-interval supply input, complete-coverage Theorem 2, and unconditional
complete-cover corollary are outside the selected roots. A separate reader must
still check the full mathematical fidelity, proof dependencies, endpoint
conventions, and whether the functionwise quantifiers match the intended paper
claim. The previous Linux replay applies to candidate commit `86d3458`; any
new final source snapshot must receive its own release verification.

Two targeted definition checks are formalized in
`audit/DefinitionFidelity.lean`: for all real endpoints the finite source set
is exactly the primes in the intended half-open interval, and in-block coverage
is contained in coverage allowing external targets. Both proofs were checked
with only standard Lean axioms. They do not resolve the independent review.
