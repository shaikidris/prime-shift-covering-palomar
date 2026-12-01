module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.Primorial
@[expose] public section

/-!
# Local roots for a pair of prime shifts

For a prime modulus, the residues removed by the sieve for `n (n + k)`
are zero and minus the shift. Their number determines the local density.
-/

namespace PrimeShifts

/-- Residues where the product of two shifted factors vanishes. -/
def pairRoots (p k : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun x => x * (x + k) = 0

/-- For a prime modulus, there are exactly the two displayed possible roots. -/
theorem pairRoots_eq (p k : ℕ) [Fact p.Prime] :
    pairRoots p k = {0, -(k : ZMod p)} := by
  ext x
  simp only [pairRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> simp

/-- The local roots coincide exactly when the modulus divides the shift. -/
theorem card_pairRoots (p k : ℕ) [Fact p.Prime] :
    (pairRoots p k).card = if p ∣ k then 1 else 2 := by
  rw [pairRoots_eq]
  by_cases h : p ∣ k
  · have hk : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 h
    simp [h, hk]
  · have hk : (k : ZMod p) ≠ 0 := fun hk =>
      h ((ZMod.natCast_eq_zero_iff k p).1 hk)
    simp [h, hk]

/-- For an even shift, at least one residue survives at every prime modulus. -/
theorem card_pairRoots_lt_prime (p k : ℕ) [hp : Fact p.Prime] (hk : Even k) :
    (pairRoots p k).card < p := by
  rw [card_pairRoots]
  by_cases h : p ∣ k
  · simp only [h, ite_true]
    exact lt_of_lt_of_le (by decide : 1 < 2) hp.out.two_le
  · simp only [h, ite_false]
    have hp2 : p ≠ 2 := by
      intro heq
      apply h
      rw [heq]
      exact even_iff_two_dvd.mp hk
    exact lt_of_le_of_ne hp.out.two_le hp2.symm

/-- The removed set is nonempty at every prime modulus. -/
theorem card_pairRoots_pos (p k : ℕ) [Fact p.Prime] :
    0 < (pairRoots p k).card := by
  rw [card_pairRoots]
  split_ifs <;> decide

/-- For coprime moduli, the Chinese remainder isomorphism identifies the
root set with the product of the two root sets. -/
theorem card_pairRoots_mul (m n k : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    (pairRoots (m * n) k).card = (pairRoots m k).card * (pairRoots n k).card := by
  let e := (ZMod.chineseRemainder h).toEquiv
  rw [← Finset.card_product]
  apply Finset.card_equiv e
  intro x
  simp only [pairRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product]
  have ht : x * (x + k) = 0 ↔ (ZMod.chineseRemainder h) (x * (x + k)) = 0 := by
    constructor
    · intro heq
      rw [heq, map_zero]
    · intro heq
      apply (ZMod.chineseRemainder h).injective
      simpa only [map_zero] using heq
  rw [ht, map_mul, map_add, map_natCast]
  simp [e, Prod.ext_iff]

/-- Multiplicative extension of the local removed-residue proportions. -/
noncomputable def pairDensity (k : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p =>
    (if p ∣ k then (1 : ℝ) else 2) / p

/-- The density is multiplicative on coprime moduli. -/
theorem pairDensity_multiplicative (k : ℕ) :
    (pairDensity k).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

/-- At a prime, the multiplicative factor equals the root count divided by
the modulus. -/
theorem pairDensity_prime (p k : ℕ) [hp : Fact p.Prime] :
    pairDensity k p = ((pairRoots p k).card : ℝ) / p := by
  have hpf : p.primeFactors = {p} := by
    simpa only [pow_one] using Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) hp.out
  rw [pairDensity, ArithmeticFunction.prodPrimeFactors_apply hp.out.ne_zero, hpf,
    Finset.prod_singleton, card_pairRoots]
  split_ifs <;> norm_num

/-- The local density satisfies the positivity required by `BoundingSieve`. -/
theorem pairDensity_prime_pos (p k : ℕ) [hp : Fact p.Prime] :
    0 < pairDensity k p := by
  rw [pairDensity_prime]
  exact div_pos (by exact_mod_cast card_pairRoots_pos p k)
    (by exact_mod_cast hp.out.pos)

/-- Even shifts give local densities strictly below one at every prime. -/
theorem pairDensity_prime_lt_one (p k : ℕ) [hp : Fact p.Prime] (hk : Even k) :
    pairDensity k p < 1 := by
  rw [pairDensity_prime, div_lt_one (by exact_mod_cast hp.out.pos)]
  exact_mod_cast card_pairRoots_lt_prime p k hk

/-- The two-factor sieve over integer inputs in `[A,B)`. Its support records
the product `n(n+k)`, and its local density is the product of the
prime-modulus root proportions. -/
noncomputable def pairBoundingSieve (A B k z : ℕ) (hk : Even k) : BoundingSieve where
  support := (Finset.Ico A B).image fun n => n * (n + k)
  prodPrimes := primorial z
  prodPrimes_squarefree := _root_.squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((B - A : ℕ) : ℝ)
  nu := pairDensity k
  nu_mult := pairDensity_multiplicative k
  nu_pos_of_prime := by
    intro p hp _
    letI : Fact p.Prime := ⟨hp⟩
    exact pairDensity_prime_pos p k
  nu_lt_one_of_prime := by
    intro p hp _
    letI : Fact p.Prime := ⟨hp⟩
    exact pairDensity_prime_lt_one p k hk

/-- The product map is strictly increasing on the natural-number inputs. -/
theorem pairProduct_strictMono (k : ℕ) :
    StrictMono (fun n : ℕ => n * (n + k)) := by
  intro a b hab
  calc
    a * (a + k) ≤ a * (b + k) :=
      Nat.mul_le_mul_left a (Nat.add_le_add_right (Nat.le_of_lt hab) k)
    _ < b * (b + k) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)

/-- The product-valued support has exactly one point per input in the block. -/
theorem pairBoundingSieve_card_support (A B k z : ℕ) (hk : Even k) :
    (pairBoundingSieve A B k z hk).support.card = B - A := by
  simp only [pairBoundingSieve, Finset.card_image_of_injective _
    (pairProduct_strictMono k).injective, Nat.card_Ico]

/-- Divisibility counts on the product support are the corresponding input
counts in the original interval. -/
theorem pairBoundingSieve_multSum (A B k z d : ℕ) (hk : Even k) :
    (pairBoundingSieve A B k z hk).multSum d =
      ∑ n ∈ Finset.Ico A B, if d ∣ n * (n + k) then (1 : ℝ) else 0 := by
  unfold BoundingSieve.multSum
  change (∑ x ∈ (Finset.Ico A B).image (fun n => n * (n + k)),
    if d ∣ x then (1 : ℝ) else 0) = _
  rw [Finset.sum_image fun a _ b _ h => (pairProduct_strictMono k).injective h]

end PrimeShifts
