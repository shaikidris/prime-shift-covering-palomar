# Covering Primes in an Interval by Shifts to Other Primes (Lean 4)

Lean 4 formalization of Theorem 1 of Idris Ali Shaik, *"The minimum number of shifts of size at most $D$ covering a fixed proportion of primes in $(X,X+X^\theta]$ is of order $\log X/\log\log(D/\log X)$"* ([Zenodo 10.5281/zenodo.24682582](https://doi.org/10.5281/zenodo.24682582), v1.0).

The selected solution builds with no proof placeholders in its theorem
dependencies, uses the prime number theorem and Mertens' theorems from
PNT+, and relies only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). On identical Lean sources (`4e0c2df`), hosted `palomar-standard-v1` mechanical verification (Lean, NanoDa, Con-Ron) and Verso Challenge rendering passed in [GitHub Actions run 46592373481](https://github.com/shaikidris/prime-shift-covering-palomar/actions/runs/46592373481). Independent human review remains pending.

## Selected Declarations (`comparator.json`)

- `PrimeShifts.minShiftCover_shortInterval_order`: For fixed $1/2 < \theta \le 1$ and $0 < c < 1$ under `ShortIntervalPrimeSupply θ`, there exist constants $0 < C_1 \le C_2$ (uniform over all radius functions $D(X) \le X^\theta$ with $D(X)/\log X \to \infty$) such that on every sufficiently large block $I = (X, X + X^\theta]$:
  - every $D(X)$-admissible shift set $H \subset \mathbb Z \setminus \{0\}$ covering at least $c|P|$ primes in $I$ (even allowing external prime targets) satisfies $C_1 \frac{\log X}{\log\log(D(X)/\log X)} \le |H|$; and
  - there exists a $D(X)$-admissible shift set $H$ covering at least $c|P|$ primes in $I$ with prime targets inside $I$ and $|H| \le C_2 \frac{\log X}{\log\log(D(X)/\log X)}$.
- `PrimeShifts.minShiftCover_dyadic_order`: Unconditional specialization to the dyadic interval $I = (X, 2X]$ ($\theta = 1$), discharging `ShortIntervalPrimeSupply 1` from the prime number theorem.
- `PrimeShifts.minShiftCover_sharp_fraction`: Under the quantitative lower prime-supply condition with coefficient $\lambda>0$, the in-block partial-cover construction uses at most $(e^{-\gamma}c/(\lambda(1-c))+\eta)\log X/\log\log(D(X)/\log X)$ shifts for every fixed $\eta>0$. The statement allows $0<\theta\le1$ and $0\le c<1$.

## Scope and Dependencies

- Toolchain: `leanprover/lean4:v4.35.0`.
- Dependencies: `leanprover-community/mathlib4` (`56a005855ea17e0b0958f73ec801ae140b0a1679`) and `AlexKontorovich/PrimeNumberTheoremAnd` (`2c476fa6441c607096d93c8fc7ac0a227a655dae`). The PNT+ development includes unfinished declarations outside the selected theorem dependencies; the selected roots use only the standard Lean axioms.
- Short-interval sieve inputs for $0.520 < \theta \le 21/40$ (Baker–Harman–Pintz 2001; Li 2025) and complete block coverage of order $(e^{-\gamma}+o(1))(\log X)^2/\log\log X$ (Theorem 2 under Dirichlet GRH) are not included in this Comparator selection.

## Source extraction

This candidate extracts the selected Theorem 1 proof cone from the research development at commit `cef4e19`. It ports 12 local files to Lean modules and uses the module-compatible PNT+ revision above. The broader research development is maintained separately. The extraction does not add the unfinished short-interval supply or Theorem 2 proofs.
