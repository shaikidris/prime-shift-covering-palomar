module
public import Challenge
@[expose] public section

open Finset
namespace PrimeShifts

/-- The floored finite set agrees with the intended real half-open block. -/
theorem audit_primes_in_block_iff (X Y : ℝ) (p : ℕ) :
    p ∈ primesInBlock X Y ↔ p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ X + Y := by
  simp only [primesInBlock, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    exact ⟨hp, (Nat.floor_lt' hp.ne_zero).mp hlo, (Nat.le_floor_iff' hp.ne_zero).mp hhi⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨(Nat.floor_lt' hp.ne_zero).mpr hlo, (Nat.le_floor_iff' hp.ne_zero).mpr hhi⟩, hp⟩

/-- Every in-block hit is also a hit when external targets are allowed. -/
theorem audit_in_block_coverage_subset (X Y : ℝ) (H : Finset ℤ) :
    coveredPrimesInBlock X Y H ⊆ coveredPrimes X Y H := by
  intro p hp
  obtain ⟨hpblock, h, hh, q, hq, heq⟩ := mem_filter.mp hp
  have hqprime : q.Prime := (mem_filter.mp hq).2
  apply mem_filter.mpr
  refine ⟨hpblock, h, hh, ?_, ?_⟩
  · rw [heq]
    exact Int.natCast_nonneg q
  · rw [heq, Int.toNat_natCast]
    exact hqprime

#print axioms PrimeShifts.audit_primes_in_block_iff
#print axioms PrimeShifts.audit_in_block_coverage_subset
end PrimeShifts
