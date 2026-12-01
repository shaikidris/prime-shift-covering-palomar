module
public import PrimeShifts.DenominatorRadicalGrouping
@[expose] public section

/-! Multiplicative counts of factorizations subject to a coprimality constraint. -/

namespace PrimeShifts
open Finset

/-- The coprimality indicator, set to zero at zero. -/
noncomputable def coprimeIndicator (k : ℕ) : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else if n.Coprime k then 1 else 0
  map_zero' := by simp

/-- Evaluation away from zero. -/
theorem coprimeIndicator_apply (k n : ℕ) (hn : n ≠ 0) :
    coprimeIndicator k n = if n.Coprime k then 1 else 0 := by
  simp [coprimeIndicator, hn]

/-- The coprimality indicator is multiplicative. -/
theorem coprimeIndicator_mult (k : ℕ) : (coprimeIndicator k).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [coprimeIndicator]
  · intro m n hm hn _
    rw [coprimeIndicator_apply k (m*n) (mul_ne_zero hm hn),
      coprimeIndicator_apply k m hm, coprimeIndicator_apply k n hn]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all

/-- Count factorizations with the second factor coprime to the shift. -/
noncomputable def splitCount (k : ℕ) : ArithmeticFunction ℕ :=
  ArithmeticFunction.zeta * coprimeIndicator k

/-- The constrained factorization count is multiplicative. -/
theorem splitCount_mult (k : ℕ) : (splitCount k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul (coprimeIndicator_mult k)

/-- The count equals the number of divisors coprime to the shift. -/
theorem splitCount_apply (k n : ℕ) :
    splitCount k n = (n.divisors.filter (fun b => b.Coprime k)).card := by
  rw [splitCount, ArithmeticFunction.zeta_mul_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  have hb0 : b ≠ 0 := by
    intro he
    subst b
    simp at hb
  rw [coprimeIndicator_apply k b hb0]

/-- A prime-power factor has the expected one or `e+1` splittings. -/
theorem splitCount_prime_pow (k p e : ℕ) (hp : p.Prime) :
    splitCount k (p^e) = if p ∣ k then 1 else e+1 := by
  rw [splitCount_apply]
  by_cases hpk : p ∣ k
  · simp only [hpk, ite_true]
    have hs : ((p^e).divisors.filter (fun b => b.Coprime k)) = {1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hc⟩
        obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hp e).mp hb
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hpdiv : p ∣ p^j := dvd_pow_self p hj0
          have hcop : p.Coprime k := hc.coprime_dvd_left hpdiv
          exact False.elim ((hp.coprime_iff_not_dvd.mp hcop) hpk)
      · intro hb
        subst b
        simp [Nat.one_mem_divisors.mpr (pow_ne_zero e hp.ne_zero)]
    rw [hs]
    simp
  · simp only [hpk, ite_false]
    have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr hpk
    have hs : ((p^e).divisors.filter (fun b => b.Coprime k)) = (p^e).divisors := by
      apply Finset.filter_true_of_mem
      intro b hb
      exact hcop.pow_left e |>.coprime_dvd_left (Nat.dvd_of_mem_divisors hb)
    rw [hs, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

end PrimeShifts
