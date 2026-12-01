module
public import PrimeShifts.DenominatorDivisorWeights
@[expose] public section

/-! Grouping the two-variable harmonic sum by its squarefree radical. -/

namespace PrimeShifts
open Finset

/-- Product of the distinct prime factors of a pair product. -/
noncomputable def pairRad (ab : ℕ × ℕ) : ℕ :=
  ∏ p ∈ (ab.1 * ab.2).primeFactors, p

/-- The squarefree radical divides the pair product. -/
theorem pairRad_dvd (ab : ℕ × ℕ) : pairRad ab ∣ ab.1 * ab.2 := by
  exact Nat.prod_primeFactors_dvd _

/-- Radicals of pairs in the box occur in the truncated sieve denominator. -/
theorem pairRad_mem (m z z₀ : ℕ) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z)
    (ab : ℕ × ℕ) (ha : ab.1 ∈ Icc 1 m) (hb : ab.2 ∈ Icc 1 m) :
    pairRad ab ∈ (primorial z).divisors.filter (· ≤ z₀) := by
  have ha1 := (mem_Icc.mp ha).1
  have hb1 := (mem_Icc.mp hb).1
  have hapos : 0 < ab.1 := by omega
  have hbpos : 0 < ab.2 := by omega
  have habpos : 0 < ab.1 * ab.2 := Nat.mul_pos hapos hbpos
  have hab_le : ab.1 * ab.2 ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2
  have hradle : pairRad ab ≤ ab.1 * ab.2 := Nat.le_of_dvd habpos (pairRad_dvd ab)
  have hrad_div : pairRad ab ∣ primorial z := by
    unfold pairRad
    apply (Nat.prod_primeFactors_dvd_iff (primorial_pos z).ne').2
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpab : p ∣ ab.1 * ab.2 := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ ab.1 * ab.2 := Nat.le_of_dvd habpos hpab
    have hpz : p ≤ z := le_trans hple (le_trans hab_le (le_trans hm hz))
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpprime.dvd_primorial_iff.mpr hpz,
      (primorial_pos z).ne'⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_div, (primorial_pos z).ne'⟩,
    le_trans hradle (le_trans hab_le hm)⟩

/-- Partition the harmonic sum into radical fibers. -/
theorem harmonic_group (m k z z₀ : ℕ) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z) :
    (∑ a ∈ Icc 1 m, ∑ b ∈ (Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k),
      (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ))) =
    ∑ d ∈ (primorial z).divisors.filter (· ≤ z₀),
      ∑ ab ∈ ((Icc 1 m).product ((Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k))).filter
        (fun ab => pairRad ab = d), (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) := by
  rw [← Finset.sum_product']
  apply Eq.symm
  apply Finset.sum_fiberwise_of_maps_to
  intro ab hab
  have h := Finset.mem_product.mp hab
  exact pairRad_mem m z z₀ hm hz ab h.1 (Finset.mem_filter.mp h.2).1

/-- The denominator bound follows from the explicit radical-fiber inequality. -/
theorem denominator_from_radical_fibers (A B m k z z₀ M : ℕ) (hk : Even k)
    (hk0 : k ≠ 0) (hm : m^2 ≤ z₀) (hz : z₀ ≤ z)
    (hfiber : ∀ d ∈ (primorial z).divisors.filter (· ≤ z₀),
      (∑ ab ∈ ((Icc 1 m).product ((Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k))).filter
        (fun ab => pairRad ab = d), (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ))) ≤
      (∏ p ∈ d.primeFactors, ∑ e ∈ Ico 1 (M+1),
        ((if p ∣ k then 1 else e+1 : ℕ) : ℝ) / (p : ℝ)^e)) :
    (Real.log ((m : ℝ) + 1))^2 / (2 * singularFactor k) ≤
      selbergDenom (pairBoundingSieve A B k z hk) z₀ := by
  have hlower := double_harmonic_lower m k hk0
  rw [harmonic_group m k z z₀ hm hz] at hlower
  apply le_trans hlower
  unfold selbergDenom
  apply Finset.sum_le_sum
  intro d hd
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      (_root_.squarefree_primorial z)
  exact (hfiber d hd).trans (local_products_le A B k z d M hk hsq)

/-- An integer below `M` divides the `M`th power of its radical. -/
theorem pair_product_dvd_radical_pow (ab : ℕ × ℕ) (M : ℕ)
    (hab : ab.1 * ab.2 ≠ 0) (hM : ab.1 * ab.2 ≤ M) :
    ab.1 * ab.2 ∣ (pairRad ab)^M := by
  have hrad : pairRad ab ≠ 0 := by
    unfold pairRad
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply (Nat.factorization_le_iff_dvd hab (pow_ne_zero M hrad)).mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ ab.1 * ab.2
    · have hpmem : p ∈ (ab.1 * ab.2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, hab⟩
      have hpdiv : p ∣ pairRad ab := by
        unfold pairRad
        exact Finset.dvd_prod_of_mem _ hpmem
      have hpf : 1 ≤ (pairRad ab).factorization p := by
        apply (hp.pow_dvd_iff_le_factorization hrad).mp
        simpa using hpdiv
      have hnsmall := Nat.factorization_lt p hab
      nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- Embed a radical fiber into an unrestricted finite divisor set. -/
theorem radical_fiber_subset (m k d : ℕ) (hd0 : d ≠ 0) :
    ((Icc 1 m).product ((Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k))).filter
        (fun ab => pairRad ab = d) ⊆
      ((d^(m^2)).divisors.product (d^(m^2)).divisors).filter
        (fun ab => (ab.1 * ab.2 ∣ d^(m^2)) ∧ d ∣ ab.1 * ab.2 ∧ ab.2.Coprime k) := by
  intro ab hab
  have h := Finset.mem_filter.mp hab
  have hp := Finset.mem_product.mp h.1
  have ha := Finset.mem_Icc.mp hp.1
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1
  have hbcop := (Finset.mem_filter.mp hp.2).2.2
  have hprodpos : 0 < ab.1 * ab.2 := Nat.mul_pos (by omega) (by omega)
  have hprodle : ab.1 * ab.2 ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ha.2 hb.2
  have hproddiv : ab.1 * ab.2 ∣ d^(m^2) := by
    have hh := pair_product_dvd_radical_pow ab (m^2) (Nat.ne_of_gt hprodpos) hprodle
    simpa [h.2] using hh
  have hadiv : ab.1 ∣ d^(m^2) := (dvd_mul_right ab.1 ab.2).trans hproddiv
  have hbdiv : ab.2 ∣ d^(m^2) := (dvd_mul_left ab.2 ab.1).trans hproddiv
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hadiv, pow_ne_zero _ hd0⟩,
       Nat.mem_divisors.mpr ⟨hbdiv, pow_ne_zero _ hd0⟩⟩
  · refine ⟨hproddiv, ?_, hbcop⟩
    simpa [h.2] using pairRad_dvd ab

/-- Enlarge each fiber without reducing its nonnegative harmonic weight. -/
theorem radical_fiber_enlargement (m k d : ℕ) (hd0 : d ≠ 0) :
    (∑ ab ∈ ((Icc 1 m).product ((Icc 1 m).filter (fun b => Odd b ∧ b.Coprime k))).filter
        (fun ab => pairRad ab = d), (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ))) ≤
    ∑ ab ∈ ((d^(m^2)).divisors.product (d^(m^2)).divisors).filter
        (fun ab => (ab.1 * ab.2 ∣ d^(m^2)) ∧ d ∣ ab.1 * ab.2 ∧ ab.2.Coprime k),
          (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (radical_fiber_subset m k d hd0)
  intro ab _ _
  positivity

end PrimeShifts
