module
public import PrimeShifts.DenominatorSplitCount
@[expose] public section

/-! Finite divisor-pair fibers of the radical decomposition. -/

namespace PrimeShifts
open Finset

theorem divisor_pair_fiber (d M k n : ℕ) (hn : n ∈ (d^M).divisors.filter (d ∣ ·)) :
    (((d^M).divisors.product (d^M).divisors).filter
      (fun ab => (ab.1 * ab.2 ∣ d^M) ∧ d ∣ ab.1 * ab.2 ∧ ab.2.Coprime k)).filter
        (fun ab => ab.1 * ab.2 = n) =
    n.divisorsAntidiagonal.filter (fun ab => ab.2.Coprime k) := by
  have hndvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
  have hdvd := (Finset.mem_filter.mp hn).2
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hn).1)
  have hpow0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).2
  ext ab
  rcases ab with ⟨a, b⟩
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨_, _, _, hc⟩, heq⟩
    exact ⟨⟨heq, hn0⟩, hc⟩
  · rintro ⟨⟨heq, _⟩, hc⟩
    have ha : a ∣ d^M := by
      apply (dvd_mul_right a b).trans
      rw [heq]
      exact hndvd
    have hb : b ∣ d^M := by
      apply (dvd_mul_left b a).trans
      rw [heq]
      exact hndvd
    have hprod : (a,b) ∈ (d^M).divisors.product (d^M).divisors :=
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hpow0⟩, Nat.mem_divisors.mpr ⟨hb, hpow0⟩⟩
    exact ⟨⟨hprod, by simpa [heq] using hndvd, by simpa [heq] using hdvd, hc⟩, heq⟩

theorem antidiagonal_weight_sum (k n : ℕ) (_hn : n ≠ 0) :
    (∑ ab ∈ n.divisorsAntidiagonal.filter (fun ab => ab.2.Coprime k),
      (1 : ℝ) / ab.1 * ((1 : ℝ) / ab.2)) = (splitCount k n : ℝ) / n := by
  rw [splitCount_apply]
  have ht : ∀ ab ∈ n.divisorsAntidiagonal, (1 : ℝ) / ab.1 * ((1 : ℝ) / ab.2) = 1 / (n : ℝ) := by
    intro ab hab
    have heq := (Nat.mem_divisorsAntidiagonal.mp hab).1
    rw [one_div_mul_one_div, ← Nat.cast_mul, heq]
  rw [Finset.sum_congr rfl (fun ab hab => ht ab (Finset.mem_filter.mp hab).1)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hc : (n.divisorsAntidiagonal.filter (fun ab => ab.2.Coprime k)).card =
      (n.divisors.filter (fun b => b.Coprime k)).card := by
    have h := Nat.sum_divisorsAntidiagonal' (n := n)
      (fun _ b => if b.Coprime k then (1 : ℕ) else 0)
    simp only [← Finset.sum_filter] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  rw [hc]
  ring

theorem enlarged_sum_eq_divisor_sum (d M k : ℕ) :
    (∑ ab ∈ ((d^M).divisors.product (d^M).divisors).filter
      (fun ab => (ab.1 * ab.2 ∣ d^M) ∧ d ∣ ab.1 * ab.2 ∧ ab.2.Coprime k),
      (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ))) =
    ∑ n ∈ (d^M).divisors.filter (d ∣ ·), (splitCount k n : ℝ) / n := by
  have hm : ∀ ab ∈ ((d^M).divisors.product (d^M).divisors).filter
      (fun ab => (ab.1 * ab.2 ∣ d^M) ∧ d ∣ ab.1 * ab.2 ∧ ab.2.Coprime k),
      ab.1 * ab.2 ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro ab hab
    have h := Finset.mem_filter.mp hab
    have hz : d^M ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_product.mp h.1).1).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2.1, hz⟩, h.2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [divisor_pair_fiber d M k n hn]
  exact antidiagonal_weight_sum k n (Nat.ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hn).1))

end PrimeShifts
