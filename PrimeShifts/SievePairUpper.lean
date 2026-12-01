module
public import PrimeShifts.Definitions
public import PrimeShifts.MoebiusCancellation
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section

/-!
# Shifted prime-pair upper bound via the Selberg `Λ²` sieve

The harmonic and optimal-weight lemmas in this module support the intended
shifted prime-pair upper bound. The concrete sieve, denominator lower bound,
and finite prime-pair estimates are proved in separate modules. Their
asymptotic application to the covering theorem remains to be assembled.
-/

namespace PrimeShifts

open Finset Nat Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- Odd-prime singular-series factor `F(n) = ∏_{p ∈ n.primeFactors, 2 < p} (p - 1) / (p - 2)`. -/
noncomputable def singularFactor (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Subset of `primesInBlock X Y` covered by a single shift `h : ℤ` (allowing external targets). -/
noncomputable def coveredBySingleShift (X Y : ℝ) (h : ℤ) : Finset ℕ :=
  (primesInBlock X Y).filter fun p => 0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat.Prime

lemma one_le_singularFactor (n : ℕ) : 1 ≤ singularFactor n := by
  unfold singularFactor
  refine Finset.one_le_prod₀ fun p hp => ?_
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  apply (le_div_iff₀ (show (0 : ℝ) < (p : ℝ) - 2 by linarith)).2
  linarith

lemma singularFactor_pos (n : ℕ) : 0 < singularFactor n :=
  lt_of_lt_of_le zero_lt_one (one_le_singularFactor n)

/-! ### Section 1: Primorial squarefreeness and elementary harmonic / geometric bounds -/

private lemma squarefree_primorial (z : ℕ) : Squarefree (primorial z) :=
  _root_.squarefree_primorial z

lemma log_add_one_le_harmonic (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ (harmonic m : ℝ) := by
  have h0 : (0 : ℝ) ≤ eulerMascheroniSeq m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [eulerMascheroniSeq_zero]
    · exact le_of_lt (by simpa [eulerMascheroniSeq_zero] using strictMono_eulerMascheroniSeq hm)
  unfold eulerMascheroniSeq at h0
  linarith

private lemma odd_harmonic_ge_half_log (m : ℕ) :
    Real.log ((m : ℝ) + 1) / 2 ≤ ∑ a ∈ (Finset.Icc 1 m).filter Odd, (1 : ℝ) / (a : ℝ) := by
  have hharm : (harmonic m : ℝ) = ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  suffices hsum : (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) ≤
      2 * ∑ a ∈ (Finset.Icc 1 m).filter Odd, (1 : ℝ) / (a : ℝ) by
    linarith [log_add_one_le_harmonic m]
  let g : ℕ → ℕ := fun j => if Odd j then j else j - 1
  have hg_mem : ∀ j ∈ Finset.Icc 1 m, g j ∈ (Finset.Icc 1 m).filter Odd := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    by_cases hodd : Odd j
    · simp [g, hodd, hj1, hjm]
    · have heven : Even j := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      have hr : 1 ≤ r := by omega
      have hodd' : Odd (r + r - 1) := ⟨r - 1, by omega⟩
      simp only [g, hodd, ite_false, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hodd'⟩
  have hterm : ∀ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ (1 : ℝ) / (g j : ℝ) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    by_cases hodd : Odd j
    · simp [g, hodd]
    · have heven : Even j := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      have hr : 1 ≤ r := by omega
      have hgpos : (0 : ℝ) < ((r + r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + r - 1 by omega)
      have hgle : ((r + r - 1 : ℕ) : ℝ) ≤ ((r + r : ℕ) : ℝ) := by exact_mod_cast (show r + r - 1 ≤ r + r by omega)
      simp only [g, hodd, ite_false]
      exact one_div_le_one_div_of_le hgpos hgle
  calc
    (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (g j : ℝ) := Finset.sum_le_sum hterm
    _ = ∑ a ∈ (Finset.Icc 1 m).filter Odd,
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => g j = a), (1 : ℝ) / (g j : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to hg_mem]
    _ ≤ ∑ a ∈ (Finset.Icc 1 m).filter Odd, (2 : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hsub : (Finset.Icc 1 m).filter (fun j => g j = a) ⊆ {a, a + 1} := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjI, hja⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hodd : Odd j
            · simp [g, hodd] at hja; left; exact hja
            · simp [g, hodd] at hja
              have hj1 := (Finset.mem_Icc.mp hjI).1
              right
              omega
          have hcard : ((Finset.Icc 1 m).filter (fun j => g j = a)).card ≤ 2 :=
            (Finset.card_le_card hsub).trans (Finset.card_insert_le a {a + 1})
          have heq : ∑ j ∈ (Finset.Icc 1 m).filter (fun j => g j = a), (1 : ℝ) / (g j : ℝ) =
              (((Finset.Icc 1 m).filter (fun j => g j = a)).card : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
            trans ∑ _j ∈ (Finset.Icc 1 m).filter (fun j => g j = a), (1 : ℝ) / (a : ℝ)
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [(Finset.mem_filter.mp hj).2]
            · simp
          rw [heq]
          have hapos : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hapos
    _ = 2 * ∑ a ∈ (Finset.Icc 1 m).filter Odd, (1 : ℝ) / (a : ℝ) := by rw [Finset.mul_sum]

private lemma geom_sum_inv_pow_le (p M : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / ((p : ℝ) ^ e) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hp1]
  have hident : (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / ((p : ℝ) ^ e)) * ((p : ℝ) - 1) =
      (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ M) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp0
      field_simp
      ring
  rw [hident]
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ M) := by positivity
  linarith

lemma coprime_odd_harmonic_lower (m k : ℕ) (hk0 : k ≠ 0) :
    Real.log ((m : ℝ) + 1) / (2 * singularFactor k) ≤
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b => Odd b ∧ Nat.Coprime b k), (1 : ℝ) / (b : ℝ) := by
  rw [div_le_iff₀ (mul_pos two_pos (singularFactor_pos k))]
  let Sk := k.primeFactors.filter (2 < ·)
  let Bset := (Finset.Icc 1 m).filter (fun b => Odd b ∧ Nat.Coprime b k)
  let kPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (· ∣ k), p ^ (n.factorization p)
  let bPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (¬ · ∣ k), p ^ (n.factorization p)
  have hsplit : ∀ n : ℕ, n ≠ 0 → kPart n * bPart n = n := by
    intro n hn0
    dsimp [kPart, bPart]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hb_mem : ∀ n ∈ (Finset.Icc 1 m).filter Odd, bPart n ∈ Bset := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnOdd⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnm⟩
    have hn0 : n ≠ 0 := by omega
    have hkp_pos : 0 < kPart n :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
    have hbp_pos : 0 < bPart n :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
    have hbp_le : bPart n ≤ m := by
      have h1 : bPart n ≤ kPart n * bPart n := Nat.le_mul_of_pos_left _ hkp_pos
      rw [hsplit n hn0] at h1
      exact h1.trans hnm
    have hbp_odd : Odd (bPart n) := by
      have hdvd : bPart n ∣ n := ⟨kPart n, by rw [mul_comm, hsplit n hn0]⟩
      exact hnOdd.of_dvd_nat hdvd
    have hbp_cop : Nat.Coprime (bPart n) k := by
      refine Nat.coprime_of_dvd' fun p hp hpb hpk => ?_
      have hpprime : Nat.Prime p := hp
      have hmem := (hpprime.prime.dvd_finsetProd_iff
        (fun q => q ^ (n.factorization q))).mp hpb
      rcases hmem with ⟨q, hq_mem, hpq⟩
      rcases Finset.mem_filter.mp hq_mem with ⟨hq_pf, hq_nk⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hp_dvd_q : p ∣ q := hpprime.dvd_of_dvd_pow hpq
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hq_prime).mp hp_dvd_q
      exact (hq_nk (hp_eq_q ▸ hpk)).elim
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbp_pos, hbp_le⟩, hbp_odd, hbp_cop⟩
  -- Bound kPart sum via PiFinset over Sk
  let Eset : Finset (∀ _ : Sk, ℕ) := Fintype.piFinset fun _ => Finset.range (m + 1)
  let evalD : (∀ _ : Sk, ℕ) → ℕ := fun e => ∏ p : Sk, (p.1) ^ (e p)
  have hk_in_D : ∀ n ∈ (Finset.Icc 1 m).filter Odd, ∃ e ∈ Eset, evalD e = kPart n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnOdd⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnm⟩
    have hn0 : n ≠ 0 := by omega
    refine ⟨fun p => n.factorization p.1, ?_, ?_⟩
    · simp only [Eset, Fintype.mem_piFinset, Finset.mem_range]
      intro p
      have hpow_dvd : p.1 ^ (n.factorization p.1) ∣ n := Nat.ordProj_dvd n p.1
      have hpow_le : p.1 ^ (n.factorization p.1) ≤ m := (Nat.le_of_dvd (by omega) hpow_dvd).trans hnm
      have hp_gt1 : 1 < p.1 := by
        have hp2 : 2 < p.1 := (Finset.mem_filter.mp p.2).2
        omega
      have hexp_lt : n.factorization p.1 < p.1 ^ (n.factorization p.1) := Nat.lt_pow_self hp_gt1
      omega
    · dsimp [evalD, kPart]
      rw [Finset.prod_attach Sk (fun p => p ^ (n.factorization p))]
      symm
      refine Finset.prod_subset ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_pf, hpk⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
        have hp_ne2 : p ≠ 2 := by
          intro h2; subst h2
          rw [Nat.odd_iff] at hnOdd
          omega
        have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne2.symm
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpk, hk0⟩, hp_gt2⟩
      · intro p hpSk hnp
        by_cases hpf : p ∈ n.primeFactors
        · have hpk : p ∣ k :=
            (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpSk).1).2.1
          exact (hnp (Finset.mem_filter.mpr ⟨hpf, hpk⟩)).elim
        · have hzero : n.factorization p = 0 := by
            apply Finsupp.notMem_support_iff.mp
            simpa only [Nat.support_factorization] using hpf
          rw [hzero, pow_zero]
  have hprod_le : (∑ n ∈ (Finset.Icc 1 m).filter Odd, (1 : ℝ) / (n : ℝ)) ≤
      (∑ e ∈ Eset, (1 : ℝ) / (evalD e : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) := by
    rw [Finset.sum_mul_sum]
    -- Map n ↦ (Classical.choose (hk_in_D n hn), bPart n)
    let encode : ℕ → (∀ _ : Sk, ℕ) × ℕ := fun n =>
      if hn : n ∈ (Finset.Icc 1 m).filter Odd then (Classical.choose (hk_in_D n hn), bPart n)
      else (fun _ => 0, 0)
    have hencode_mem : ∀ n ∈ (Finset.Icc 1 m).filter Odd, encode n ∈ Eset ×ˢ Bset := by
      intro n hn
      simp only [encode, dif_pos hn, Finset.mem_product]
      exact ⟨(Classical.choose_spec (hk_in_D n hn)).1, hb_mem n hn⟩
    have hencode_inj : Set.InjOn encode ((Finset.Icc 1 m).filter Odd) := by
      intro n₁ hn₁ n₂ hn₂ heq
      change n₁ ∈ (Finset.Icc 1 m).filter Odd at hn₁
      change n₂ ∈ (Finset.Icc 1 m).filter Odd at hn₂
      simp only [encode, dif_pos hn₁, dif_pos hn₂, Prod.mk.injEq] at heq
      have hk1 := (Classical.choose_spec (hk_in_D n₁ hn₁)).2
      have hk2 := (Classical.choose_spec (hk_in_D n₂ hn₂)).2
      have hn1_0 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
      have hn2_0 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
      rw [← hsplit n₁ hn1_0, ← hsplit n₂ hn2_0, ← hk1, ← hk2, heq.1, heq.2]
    calc
      (∑ n ∈ (Finset.Icc 1 m).filter Odd, (1 : ℝ) / (n : ℝ))
        = ∑ n ∈ (Finset.Icc 1 m).filter Odd,
            ((1 : ℝ) / (evalD (encode n).1 : ℝ)) * ((1 : ℝ) / ((encode n).2 : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
            have hk_eq := (Classical.choose_spec (hk_in_D n hn)).2
            simp only [encode, dif_pos hn, hk_eq]
            rw [one_div_mul_one_div, ← Nat.cast_mul, hsplit n hn0]
      _ = ∑ x ∈ ((Finset.Icc 1 m).filter Odd).image encode,
            ((1 : ℝ) / (evalD x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
            rw [Finset.sum_image fun a ha b hb hab => hencode_inj ha hb hab]
      _ ≤ ∑ x ∈ Eset ×ˢ Bset, ((1 : ℝ) / (evalD x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
            exact hencode_mem n hn
      _ = ∑ e ∈ Eset, ∑ b ∈ Bset, ((1 : ℝ) / (evalD e : ℝ)) * ((1 : ℝ) / (b : ℝ)) :=
            Finset.sum_product ..
  have hE_le : (∑ e ∈ Eset, (1 : ℝ) / (evalD e : ℝ)) ≤ singularFactor k := by
    have hpi : (∑ e ∈ Eset, (1 : ℝ) / (evalD e : ℝ)) =
        ∏ p : Sk, ∑ c ∈ Finset.range (m + 1), (1 : ℝ) / ((p.1 : ℝ) ^ c) := by
      dsimp [Eset, evalD]
      trans ∑ e ∈ Fintype.piFinset (fun _ : Sk => Finset.range (m + 1)),
          ∏ p : Sk, (1 : ℝ) / ((p.1 : ℝ) ^ (e p))
      · refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Nat.cast_prod, Nat.cast_pow, one_div, Finset.prod_inv_distrib]
        rw [Finset.univ_eq_attach]
      · exact (Finset.prod_univ_sum (fun _ : Sk => Finset.range (m + 1))
          (fun (p : Sk) (c : ℕ) => (1 : ℝ) / ((p.1 : ℝ) ^ c))).symm
    rw [hpi, singularFactor, ← Finset.prod_coe_sort Sk]
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
    have hp2 : 2 < p.1 := (Finset.mem_filter.mp p.2).2
    have hpR : (2 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp2
    calc
      (∑ c ∈ Finset.range (m + 1), (1 : ℝ) / ((p.1 : ℝ) ^ c))
        ≤ (p.1 : ℝ) / ((p.1 : ℝ) - 1) := geom_sum_inv_pow_le p.1 m (by omega)
      _ ≤ ((p.1 : ℝ) - 1) / ((p.1 : ℝ) - 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
  have hodd := odd_harmonic_ge_half_log m
  have hBnonneg : 0 ≤ ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : Real.log ((m : ℝ) + 1) / 2 ≤ singularFactor k * ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) :=
    hodd.trans (hprod_le.trans (mul_le_mul_of_nonneg_right hE_le hBnonneg))
  linarith

/-! ### Section 2: Optimal Selberg `Λ²` weights on an abstract `BoundingSieve` -/

/-- The truncated Selberg denominator associated with a bounding sieve. -/
noncomputable def selbergDenom (s : BoundingSieve) (z₀ : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z₀), s.selbergTerms l

private lemma one_le_selbergDenom (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    1 ≤ selbergDenom s z₀ := by
  unfold selbergDenom
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z₀) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, hz₀⟩
  have h1val : s.selbergTerms 1 = 1 := s.selbergTerms_isMultiplicative.1
  calc
    (1 : ℝ) = s.selbergTerms 1 := h1val.symm
    _ ≤ ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z₀), s.selbergTerms l :=
      Finset.single_le_sum (fun l hl => (s.selbergTerms_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le) h1mem

private noncomputable def selbergOptW (s : BoundingSieve) (z₀ : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ d ≤ z₀ then
    (μ d : ℝ) / (s.nu d * selbergDenom s z₀) *
      ∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀), s.selbergTerms (d * t)
  else 0

private lemma selbergOptW_one (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    selbergOptW s z₀ 1 = 1 := by
  unfold selbergOptW
  rw [if_pos ⟨one_dvd _, hz₀⟩]
  have hS : selbergDenom s z₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_selbergDenom s hz₀))
  have hnu1 : s.nu 1 = 1 := s.nu_mult.1
  have hμ1 : (μ 1 : ℝ) = 1 := by simp
  simp only [Nat.div_one, one_mul, hnu1, hμ1]
  unfold selbergDenom at hS
  unfold selbergDenom
  field_simp

private lemma selbergOptW_eq_zero_of_gt (s : BoundingSieve) (z₀ d : ℕ) (hd : z₀ < d) :
    selbergOptW s z₀ d = 0 := by
  unfold selbergOptW
  rw [if_neg]
  omega

/-- The squared Selberg weight is supported on integers up to the square of
the original weight cutoff. -/
private lemma lambdaSquared_selbergOptW_eq_zero_of_gt
    (s : BoundingSieve) (z₀ d : ℕ) (hd : z₀ ^ 2 < d) :
    BoundingSieve.lambdaSquared (selbergOptW s z₀) d = 0 := by
  unfold BoundingSieve.lambdaSquared
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases haCut : a ≤ z₀
  · by_cases hbCut : b ≤ z₀
    · have haPos : 0 < a := Nat.pos_of_mem_divisors ha
      have hbPos : 0 < b := Nat.pos_of_mem_divisors hb
      have hlcm : Nat.lcm a b ≤ a * b :=
        Nat.le_of_dvd (Nat.mul_pos haPos hbPos) (Nat.lcm_dvd_mul a b)
      have hab : a * b ≤ z₀ ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul haCut hbCut
      have hne : d ≠ Nat.lcm a b := by omega
      simp [hne]
    · have hw : selbergOptW s z₀ b = 0 :=
        selbergOptW_eq_zero_of_gt s z₀ b (Nat.lt_of_not_ge hbCut)
      simp [hw]
  · have hw : selbergOptW s z₀ a = 0 :=
      selbergOptW_eq_zero_of_gt s z₀ a (Nat.lt_of_not_ge haCut)
    simp [hw]

private lemma abs_selbergOptW_le_one (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) (d : ℕ) :
    |selbergOptW s z₀ d| ≤ 1 := by
  unfold selbergOptW
  split_ifs with h
  · rcases h with ⟨hdP, hdz⟩
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have hP_sq : Squarefree s.prodPrimes := s.prodPrimes_squarefree
    have hmul : d * (s.prodPrimes / d) = s.prodPrimes := Nat.mul_div_cancel' hdP
    have hcop_dP : Nat.Coprime d (s.prodPrimes / d) := by
      rw [← hmul] at hP_sq
      exact (Nat.squarefree_mul_iff.mp hP_sq).1
    have hμabs : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd_sq
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hS_pos : 0 < selbergDenom s z₀ := lt_of_lt_of_le zero_lt_one (one_le_selbergDenom s hz₀)
    have hsum_nonneg : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀),
        s.selbergTerms (d * t) := by
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_dvd : t ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
      have hdt_dvd : d * t ∣ s.prodPrimes := hmul ▸ Nat.mul_dvd_mul_left d ht_dvd
      exact (s.selbergTerms_pos hdt_dvd).le
    rw [abs_mul, abs_div, hμabs, abs_of_pos (mul_pos hnu_pos hS_pos), abs_of_nonneg hsum_nonneg]
    -- Use `sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv`
    have hinv := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
    have hfilt_eq : (∑ l ∈ s.prodPrimes.divisors, if l ∣ d then s.selbergTerms l else 0) =
        ∑ r ∈ d.divisors, s.selbergTerms r := by
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP]
    rw [hfilt_eq] at hinv
    have hst_pos : 0 < s.selbergTerms d := s.selbergTerms_pos hdP
    have hfactor : (∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀),
        s.selbergTerms (d * t)) =
        s.selbergTerms d * ∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀),
          s.selbergTerms t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_dvd : t ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
      exact s.selbergTerms_isMultiplicative.map_mul_of_coprime (hcop_dP.coprime_dvd_right ht_dvd)
    have hprod_le : (∑ r ∈ d.divisors, s.selbergTerms r) *
        (∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀), s.selbergTerms t) ≤
        selbergDenom s z₀ := by
      rw [Finset.sum_mul_sum]
      let Tset := (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀)
      let mulMap : ℕ × ℕ → ℕ := fun x => x.1 * x.2
      have hmaps : ∀ x ∈ d.divisors ×ˢ Tset, mulMap x ∈ s.prodPrimes.divisors.filter (· ≤ z₀) := by
        intro x hx
        rcases Finset.mem_product.mp hx with ⟨hr, ht⟩
        rcases Finset.mem_filter.mp ht with ⟨ht_div, hdt_le⟩
        have hr_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hr
        have ht_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors ht_div
        have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP)
        have hr_le : x.1 ≤ d := Nat.le_of_dvd hd_pos hr_dvd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul ▸ Nat.mul_dvd_mul hr_dvd ht_dvd,
          s.prodPrimes_ne_zero⟩, (Nat.mul_le_mul_right x.2 hr_le).trans hdt_le⟩
      have hinj : Set.InjOn mulMap (↑(d.divisors ×ˢ Tset) : Set (ℕ × ℕ)) := by
        intro x hx y hy hxy
        change x ∈ d.divisors ×ˢ Tset at hx
        change y ∈ d.divisors ×ˢ Tset at hy
        rcases Finset.mem_product.mp hx with ⟨hrx, htx⟩
        rcases Finset.mem_product.mp hy with ⟨hry, hty⟩
        have hrx_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hrx
        have hry_dvd : y.1 ∣ d := Nat.dvd_of_mem_divisors hry
        have htx_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp htx).1
        have hty_dvd : y.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hty).1
        have hcop_x : Nat.Coprime x.2 d := (hcop_dP.coprime_dvd_right htx_dvd).symm
        have hcop_y : Nat.Coprime y.2 d := (hcop_dP.coprime_dvd_right hty_dvd).symm
        have hgx : Nat.gcd (x.1 * x.2) d = x.1 := by
          rw [mul_comm, hcop_x.gcd_mul_left_cancel, Nat.gcd_eq_left hrx_dvd]
        have hgy : Nat.gcd (y.1 * y.2) d = y.1 := by
          rw [mul_comm, hcop_y.gcd_mul_left_cancel, Nat.gcd_eq_left hry_dvd]
        change x.1 * x.2 = y.1 * y.2 at hxy
        have hx1 : x.1 = y.1 := by rw [← hgx, ← hgy, hxy]
        have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hrx
        have hx2 : x.2 = y.2 := by
          rw [← hx1] at hxy
          exact Nat.eq_of_mul_eq_mul_left hx1_pos hxy
        exact Prod.ext hx1 hx2
      calc
        (∑ r ∈ d.divisors, ∑ t ∈ Tset, s.selbergTerms r * s.selbergTerms t)
          = ∑ x ∈ d.divisors ×ˢ Tset, s.selbergTerms (mulMap x) := by
              rw [← Finset.sum_product']
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases Finset.mem_product.mp hx with ⟨hr, ht⟩
              have hr_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hr
              have ht_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
              exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
                ((hcop_dP.coprime_dvd_left hr_dvd).coprime_dvd_right ht_dvd)).symm
        _ = ∑ u ∈ (d.divisors ×ˢ Tset).image mulMap, s.selbergTerms u := by
              rw [Finset.sum_image fun a ha b hb hab => hinj ha hb hab]
        _ ≤ selbergDenom s z₀ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ =>
                (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
              exact hmaps x hx
    -- Combine `hinv`, `hfactor`, and `hprod_le`
    have hnu_inv : (s.nu d)⁻¹ = (∑ r ∈ d.divisors, s.selbergTerms r) / s.selbergTerms d := by
      rw [hinv, mul_div_cancel_left₀ _ hst_pos.ne']
    rw [hfactor, one_div_mul_eq_div]
    rw [div_le_one (mul_pos hnu_pos hS_pos)]
    have hrel : s.selbergTerms d = s.nu d * ∑ r ∈ d.divisors, s.selbergTerms r := by
      rw [hinv]
      field_simp
    rw [hrel]
    calc
      s.nu d * (∑ r ∈ d.divisors, s.selbergTerms r) *
          ∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀), s.selbergTerms t
        = s.nu d * ((∑ r ∈ d.divisors, s.selbergTerms r) *
            ∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀), s.selbergTerms t) := by ring
      _ ≤ s.nu d * selbergDenom s z₀ := mul_le_mul_of_nonneg_left hprod_le hnu_pos.le
  · simp

/-- A uniform divisor-count bound for a squared Selberg coefficient. -/
private lemma abs_lambdaSquared_selbergOptW_le
    (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) (d : ℕ) :
    |BoundingSieve.lambdaSquared (selbergOptW s z₀) d| ≤ (d.divisors.card : ℝ) ^ 2 := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors,
        |∑ b ∈ d.divisors,
          if d = Nat.lcm a b then selbergOptW s z₀ a * selbergOptW s z₀ b else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ d.divisors, ∑ _b ∈ d.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ ∑ b ∈ d.divisors,
            |if d = Nat.lcm a b then selbergOptW s z₀ a * selbergOptW s z₀ b else 0| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ d.divisors, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro b hb
          split_ifs
          · rw [abs_mul]
            exact mul_le_one₀ (abs_selbergOptW_le_one s hz₀ a)
              (abs_nonneg _) (abs_selbergOptW_le_one s hz₀ b)
          · simp
    _ = (d.divisors.card : ℝ) ^ 2 := by simp [pow_two]

/-- The sieve remainder only involves divisors up to the squared cutoff, with
each coefficient bounded by the square of its divisor count. -/
private lemma errSum_selbergOptW_le
    (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    s.errSum (BoundingSieve.lambdaSquared (selbergOptW s z₀)) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z₀ ^ 2),
        (d.divisors.card : ℝ) ^ 2 * |s.rem d| := by
  unfold BoundingSieve.errSum
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hcut : d ≤ z₀ ^ 2
  · simp only [hcut, ite_true]
    exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_selbergOptW_le s hz₀ d) (abs_nonneg _)
  · have hzero : BoundingSieve.lambdaSquared (selbergOptW s z₀) d = 0 :=
      lambdaSquared_selbergOptW_eq_zero_of_gt s z₀ d (Nat.lt_of_not_ge hcut)
    simp [hcut, hzero]

/-- If each remainder is bounded by the number of divisors of its modulus,
the total optimized-weight error is at most `(z₀² + 1)^4`. -/
private lemma errSum_selbergOptW_le_power
    (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, d ≤ z₀ ^ 2 →
      |s.rem d| ≤ (d.divisors.card : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (selbergOptW s z₀)) ≤
      ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  let Q : ℕ := z₀ ^ 2 + 1
  let T := s.prodPrimes.divisors.filter (· ≤ z₀ ^ 2)
  have hcard : T.card ≤ Q := by
    calc
      T.card ≤ (Finset.range Q).card := Finset.card_le_card (by
        intro d hd
        have hcut := (Finset.mem_filter.mp hd).2
        exact Finset.mem_range.mpr (by dsimp [Q]; omega))
      _ = Q := Finset.card_range Q
  have hbound : ∀ d ∈ T,
      (d.divisors.card : ℝ) ^ 2 * |s.rem d| ≤ (Q : ℝ) ^ 3 := by
    intro d hd
    have hdmem := (Finset.mem_filter.mp hd).1
    have hdcut := (Finset.mem_filter.mp hd).2
    have hτ : (d.divisors.card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Nat.card_divisors_le_self d).trans (by dsimp [Q]; omega)
    have hτnonneg : (0 : ℝ) ≤ (d.divisors.card : ℝ) := by positivity
    have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := by positivity
    have hremd := hrem d hdmem hdcut
    calc
      _ ≤ (d.divisors.card : ℝ) ^ 2 * (d.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_left hremd (sq_nonneg _)
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) := by gcongr
      _ = (Q : ℝ) ^ 3 := by ring
  calc
    _ ≤ ∑ d ∈ T, (d.divisors.card : ℝ) ^ 2 * |s.rem d| :=
      errSum_selbergOptW_le s hz₀
    _ ≤ ∑ _d ∈ T, (Q : ℝ) ^ 3 := Finset.sum_le_sum hbound
    _ = (T.card : ℝ) * (Q : ℝ) ^ 3 := by simp
    _ ≤ (Q : ℝ) * (Q : ℝ) ^ 3 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by dsimp [Q]; ring

/-- The diagonalization and outer sum follow the Selberg-weight argument of
Arend Mellendijk in PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Selberg.lean,
revision 127b50e33f6033e2147921167a117af96d9ba4ea (Apache 2.0). -/
private lemma mainSum_selbergOptW (s : BoundingSieve) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergOptW s z₀)) = (selbergDenom s z₀)⁻¹ := by
  have hS_pos : 0 < selbergDenom s z₀ := lt_of_lt_of_le zero_lt_one (one_le_selbergDenom s hz₀)
  have hweight : ∀ d ∈ s.prodPrimes.divisors,
      s.nu d * selbergOptW s z₀ d =
        (μ d : ℝ) / selbergDenom s z₀ *
          ∑ k ∈ s.prodPrimes.divisors,
            if d ∣ k ∧ k ≤ z₀ then s.selbergTerms k else 0 := by
    intro d hdmem
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hdmem
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
    have hquotpos : 0 < s.prodPrimes / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hdP) hdpos
    have hsum :
        (∑ t ∈ (s.prodPrimes / d).divisors.filter (fun t => d * t ≤ z₀),
          s.selbergTerms (d * t)) =
        ∑ k ∈ s.prodPrimes.divisors, if d ∣ k ∧ k ≤ z₀ then s.selbergTerms k else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => d * t) ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htdiv, htz⟩
        have htP : t ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors htdiv
        have hprod : d * (s.prodPrimes / d) = s.prodPrimes := Nat.mul_div_cancel' hdP
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨hprod ▸ Nat.mul_dvd_mul_left d htP, s.prodPrimes_ne_zero⟩,
            dvd_mul_right d t, htz⟩
      · intro t₁ _ t₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hdpos heq
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkdiv, hdk, hkz⟩
        have hkP : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hkdiv
        refine ⟨k / d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.div_dvd_div_iff_right hdk hdP).mpr hkP, hquotpos.ne'⟩, ?_⟩,
          Nat.mul_div_cancel' hdk⟩
        simpa [Nat.mul_div_cancel' hdk] using hkz
      · intro t _; rfl
    by_cases hdz : d ≤ z₀
    · rw [selbergOptW, if_pos ⟨hdP, hdz⟩, ← hsum]
      have hnu : s.nu d ≠ 0 := ne_of_gt (s.nu_pos_of_dvd_prodPrimes hdP)
      field_simp
    · have hsumzero : (∑ k ∈ s.prodPrimes.divisors,
          if d ∣ k ∧ k ≤ z₀ then s.selbergTerms k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [if_neg]
        rintro ⟨hdk, hkz⟩
        have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
        have hdkle : d ≤ k := Nat.le_of_dvd hkpos hdk
        exact hdz (hdkle.trans hkz)
      rw [selbergOptW, if_neg (by exact fun h => hdz h.2), hsumzero]
      simp
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  -- Evaluate the inner sum for each `l ∈ s.prodPrimes.divisors`
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergOptW s z₀ d else 0) =
        if l ≤ z₀ then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z₀ else 0 := by
    intro l hl_mem
    calc
      _ = ∑ d ∈ s.prodPrimes.divisors, ∑ k ∈ s.prodPrimes.divisors,
          if l ∣ d ∧ d ∣ k ∧ k ≤ z₀ then
            s.selbergTerms k * (selbergDenom s z₀)⁻¹ * (μ d : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hweight d hd, ← boole_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_ite_zero, ite_zero_mul_ite_zero]
        apply if_ctx_congr Iff.rfl _ (fun _ => rfl)
        intro _
        ring
      _ = ∑ k ∈ s.prodPrimes.divisors, if k ≤ z₀ then
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
            s.selbergTerms k * (selbergDenom s z₀)⁻¹ else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        symm
        rw [← boole_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
          Finset.sum_congr rfl]
        intro d hd
        rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ← ite_and]
        apply if_ctx_congr _ _ (fun _ => rfl)
        · tauto
        intro _
        ring
      _ = if l ≤ z₀ then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z₀ else 0 := by
        rw [← Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors l
          (fun _ => if l ≤ z₀ then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z₀ else 0)
          hl_mem]
        apply Finset.sum_congr rfl
        intro k hk
        rw [moebius_sum_between_real s.prodPrimes_squarefree l k
          (Nat.dvd_of_mem_divisors hk), ← ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
        apply if_ctx_congr _ _ (fun _ => rfl)
        · rw [and_comm, eq_comm]
          apply and_congr_right
          intro heq
          rw [heq]
        · intro h
          rw [h.1]
          ring
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors,
        if l ≤ z₀ then s.selbergTerms l * (selbergDenom s z₀)⁻¹ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hinner l hl]
      split_ifs with hlz
      · have hterm : s.selbergTerms l ≠ 0 :=
          ne_of_gt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl))
        have hμ : (μ l : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl))
        field_simp
        nlinarith [hμ]
      · simp
    _ = selbergDenom s z₀ * (selbergDenom s z₀)⁻¹ ^ 2 := by
      unfold selbergDenom
      rw [Finset.sum_mul]
      simp only [Finset.sum_filter]
    _ = (selbergDenom s z₀)⁻¹ := by
      field_simp

/-- The abstract Selberg bound with the optimized weights. The error is the
explicit remainder sum supplied by Mathlib's bounding sieve. -/
private theorem siftedSum_le_selbergOptW (s : BoundingSieve) {z₀ : ℕ}
    (hz₀ : 1 ≤ z₀) :
    s.siftedSum ≤ s.totalMass / selbergDenom s z₀ +
      s.errSum (BoundingSieve.lambdaSquared (selbergOptW s z₀)) := by
  have hupper := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (selbergOptW s z₀))
    (BoundingSieve.upperMoebius_lambdaSquared (selbergOptW s z₀)
      (selbergOptW_one s hz₀))
  rw [mainSum_selbergOptW s hz₀] at hupper
  simpa only [div_eq_mul_inv] using hupper

/-- Optimized sieve bound with a finite, cutoff-controlled remainder. -/
private theorem siftedSum_le_selbergOptW_explicit (s : BoundingSieve) {z₀ : ℕ}
    (hz₀ : 1 ≤ z₀) :
    s.siftedSum ≤ s.totalMass / selbergDenom s z₀ +
      ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z₀ ^ 2),
        (d.divisors.card : ℝ) ^ 2 * |s.rem d| := by
  exact (siftedSum_le_selbergOptW s hz₀).trans
    (add_le_add_right (errSum_selbergOptW_le s hz₀) _)

/-- Optimized sieve bound when each remainder is at most its divisor count. -/
theorem siftedSum_le_selbergOptW_power (s : BoundingSieve) {z₀ : ℕ}
    (hz₀ : 1 ≤ z₀)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, d ≤ z₀ ^ 2 →
      |s.rem d| ≤ (d.divisors.card : ℝ)) :
    s.siftedSum ≤ s.totalMass / selbergDenom s z₀ +
      ((z₀ ^ 2 + 1 : ℕ) : ℝ) ^ 4 := by
  exact (siftedSum_le_selbergOptW s hz₀).trans
    (add_le_add_right (errSum_selbergOptW_le_power s hz₀ hrem) _)

end PrimeShifts
