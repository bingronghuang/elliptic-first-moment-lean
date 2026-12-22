import EllipticFirstMoment.FormalCoefficientPeriodicity

set_option autoImplicit false

/-! Actual two-index coefficient factors on one fixed small-prime
modulus and on the high prime residue fields. The mask is retained once;
the small local factors are the already constructed extended series.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem formalCoefficientModel_product_over_support (a b : ℤ) {n : ℕ}
    (hn : n ≠ 0) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    formalCoefficientModel a b n =
      ∏ p ∈ S, formalCoefficientModel a b (p ^ n.factorization p) := by
  rw [formalCoefficientModel_factorization a b hn]
  apply Finset.prod_subset hS
  intro p hp hpnot
  have he : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hpnot
  rw [he, pow_zero, formalCoefficientModel_one]

theorem formalCoefficientModel_two_three_high_product (a b : ℤ) {n : ℕ}
    (hn : n ≠ 0) (S : Finset ℕ) (hp3 : ∀ p ∈ S, 3 < p)
    (hS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S) :
    formalCoefficientModel a b n =
      formalCoefficientModel a b (2 ^ n.factorization 2) *
        formalCoefficientModel a b (3 ^ n.factorization 3) *
          ∏ p ∈ S, formalCoefficientModel a b (p ^ n.factorization p) := by
  have h2 : 2 ∉ S := by intro h; have := hp3 2 h; omega
  have h3 : 3 ∉ S := by intro h; have := hp3 3 h; omega
  have h23 : 2 ∉ insert 3 S := by simp [h2]
  have hs : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro p hp
    by_cases h2p : p = 2
    · simp [h2p]
    by_cases h3p : p = 3
    · simp [h3p]
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS p hp (by omega)))
  rw [formalCoefficientModel_product_over_support a b hn _ hs,
    Finset.prod_insert h23, Finset.prod_insert h3]
  ring

noncomputable def covarianceSmallPairCoefficient (a b : ℤ)
    (e₂ e₃ : ℕ × ℕ) : ℝ :=
  (SmallPrime.smallKappa a b : ℝ) *
    ((normalizedExtendedLocalSeries 2 a b).coeff e₂.1 *
      (normalizedExtendedLocalSeries 2 a b).coeff e₂.2) *
    ((normalizedExtendedLocalSeries 3 a b).coeff e₃.1 *
      (normalizedExtendedLocalSeries 3 a b).coeff e₃.2)

theorem covarianceSmallPairCoefficient_congr {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD SmallPrime.smallPrimePeriod])
    (hb : b ≡ b' [ZMOD SmallPrime.smallPrimePeriod]) (e₂ e₃ : ℕ × ℕ) :
    covarianceSmallPairCoefficient a b e₂ e₃ = covarianceSmallPairCoefficient a' b' e₂ e₃ := by
  have h2 : (2 : ℤ) ^ 7 ∣ SmallPrime.smallPrimePeriod := dvd_mul_right _ _
  have h3 : (3 : ℤ) ^ 7 ∣ SmallPrime.smallPrimePeriod := dvd_mul_left _ _
  unfold covarianceSmallPairCoefficient
  rw [SmallPrime.smallKappa_congr ha hb,
    normalizedExtendedLocalSeries_congr (ha.of_dvd h2) (hb.of_dvd h2),
    normalizedExtendedLocalSeries_congr (ha.of_dvd h3) (hb.of_dvd h3)]

theorem formalCoefficient0_pair_small_high (a b : ℤ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (S : Finset ℕ) (hp3 : ∀ p ∈ S, 3 < p)
    (hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S)
    (hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S) :
    formalCoefficient0 a b m * formalCoefficient0 a b n =
      covarianceSmallPairCoefficient a b (m.factorization 2, n.factorization 2)
        (m.factorization 3, n.factorization 3) *
          ∏ p ∈ S, (formalCoefficientModel a b (p ^ m.factorization p) *
            formalCoefficientModel a b (p ^ n.factorization p)) := by
  by_cases hprim : SmallPrime.PrimitiveAt 2 a b ∧ SmallPrime.PrimitiveAt 3 a b
  · have hκ : SmallPrime.smallKappa a b = 1 := by simp [SmallPrime.smallKappa, hprim]
    have h2 (j : ℕ) : formalCoefficientModel a b (2 ^ j) =
        (normalizedExtendedLocalSeries 2 a b).coeff j := by
      rw [formalCoefficientModel_apply_prime_pow ⟨2, Nat.prime_two⟩]
      simp [formalLocalSeries, hκ]
    have h3 (j : ℕ) : formalCoefficientModel a b (3 ^ j) =
        (normalizedExtendedLocalSeries 3 a b).coeff j := by
      rw [formalCoefficientModel_apply_prime_pow ⟨3, Nat.prime_three⟩]
      simp [formalLocalSeries, hκ]
    simp only [formalCoefficient0, hκ, Int.cast_one, one_mul,
      formalCoefficientModel_two_three_high_product a b hm S hp3 hmS,
      formalCoefficientModel_two_three_high_product a b hn S hp3 hnS,
      covarianceSmallPairCoefficient, h2, h3, Finset.prod_mul_distrib]
    ring
  · have hκ : SmallPrime.smallKappa a b = 0 := by simp [SmallPrime.smallKappa, hprim]
    simp only [formalCoefficient0, covarianceSmallPairCoefficient, hκ,
      Int.cast_zero, zero_mul]

noncomputable def covariancePrimePairCoefficient (p : Nat.Primes)
    (e : ℕ × ℕ) (a b : ZMod p.val) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  primeCubicCoeff p.val (a.val : ℤ) (b.val : ℤ) e.1 *
    primeCubicCoeff p.val (a.val : ℤ) (b.val : ℤ) e.2

theorem covariancePrimePairCoefficient_intCast (p : Nat.Primes) (hp : 3 < p.val)
    (e : ℕ × ℕ) (a b : ℤ) :
    covariancePrimePairCoefficient p e (a : ZMod p.val) (b : ZMod p.val) =
      (formalLocalSeries p a b).coeff e.1 * (formalLocalSeries p a b).coeff e.2
    := by
  have hnot : ¬ (p.val = 2 ∨ p.val = 3) := by omega
  simp only [covariancePrimePairCoefficient, formalLocalSeries, if_neg hnot,
    primeCubicSeries_coeff, primeCubicCoeff, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem formalCoefficient0_pair_residue_product (a b : ℤ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hp3 : ∀ p ∈ S, 3 < p)
    (hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S)
    (hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S) :
    formalCoefficient0 a b m * formalCoefficient0 a b n =
      covarianceSmallPairCoefficient a b (m.factorization 2, n.factorization 2)
        (m.factorization 3, n.factorization 3) *
          ∏ p : ↥S, covariancePrimePairCoefficient ⟨p.val, hp p.val p.property⟩
            (m.factorization p.val, n.factorization p.val)
            (a : ZMod p.val) (b : ZMod p.val) := by
  rw [formalCoefficient0_pair_small_high a b hm hn S hp3 hmS hnS]
  congr 1
  rw [← Finset.prod_coe_sort S]
  apply Finset.prod_congr rfl
  intro p hmem
  let q : Nat.Primes := ⟨p.val, hp p.val p.property⟩
  exact (congrArg₂ (fun x y : ℝ => x * y)
    (formalCoefficientModel_apply_prime_pow q a b (m.factorization p.val))
    (formalCoefficientModel_apply_prime_pow q a b (n.factorization p.val))).trans
      (covariancePrimePairCoefficient_intCast q (hp3 p.val p.property)
        (m.factorization p.val, n.factorization p.val) a b).symm

def covarianceSmallModulus : ℕ := 2 ^ 7 * 3 ^ 7

instance covarianceSmallModulus_neZero : NeZero covarianceSmallModulus := by
  unfold covarianceSmallModulus
  infer_instance

noncomputable def covarianceSmallResiduePair (e₂ e₃ : ℕ × ℕ)
    (a b : ZMod covarianceSmallModulus) : ℝ :=
  covarianceSmallPairCoefficient (a.val : ℤ) (b.val : ℤ) e₂ e₃

theorem covarianceSmallResiduePair_intCast (e₂ e₃ : ℕ × ℕ) (a b : ℤ) :
    covarianceSmallResiduePair e₂ e₃ (a : ZMod covarianceSmallModulus)
      (b : ZMod covarianceSmallModulus) = covarianceSmallPairCoefficient a b e₂ e₃ := by
  have hc (x : ℤ) : (((x : ZMod covarianceSmallModulus).val : ℤ)) ≡ x
      [ZMOD SmallPrime.smallPrimePeriod] := by
    have hm : (covarianceSmallModulus : ℤ) = SmallPrime.smallPrimePeriod := by
      norm_num [covarianceSmallModulus, SmallPrime.smallPrimePeriod]
    rw [← hm]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact covarianceSmallPairCoefficient_congr (hc a) (hc b) e₂ e₃

#print axioms formalCoefficientModel_product_over_support
#print axioms formalCoefficientModel_two_three_high_product
#print axioms covarianceSmallPairCoefficient
#print axioms covarianceSmallPairCoefficient_congr
#print axioms formalCoefficient0_pair_small_high
#print axioms covariancePrimePairCoefficient
#print axioms covariancePrimePairCoefficient_intCast
#print axioms formalCoefficient0_pair_residue_product
#print axioms covarianceSmallModulus
#print axioms covarianceSmallModulus_neZero
#print axioms covarianceSmallResiduePair
#print axioms covarianceSmallResiduePair_intCast

end EllipticFirstMoment
