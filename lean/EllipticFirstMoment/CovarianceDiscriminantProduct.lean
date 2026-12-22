import EllipticFirstMoment.CovarianceJacobiPair
import EllipticFirstMoment.CovarianceRamifiedLocal

set_option autoImplicit false

/-! Local identification of the actual signed discriminant and the
common-twist good-reduction indicator. Every prime is retained in the
finite product, including primes not occurring in the coefficient indices.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem jacobiSym_finset_product (x : ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≠ 0) :
    jacobiSym x (∏ p ∈ S, p) = ∏ p ∈ S, jacobiSym x p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hpn : p ≠ 0 := hS p (Finset.mem_insert_self _ _)
      have hSn : ∀ q ∈ S, q ≠ 0 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        jacobiSym.mul_right' x hpn (Finset.prod_ne_zero_iff.mpr hSn), ih hSn]

theorem jacobiSym_squarefree_prime_product (x : ℤ) {d : ℕ} (hd : Squarefree d) :
    jacobiSym x d = ∏ p ∈ d.primeFactors, jacobiSym x p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact jacobiSym_finset_product x _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem prime_product_extend_divisibility {R : Type*} [CommMonoid R]
    (F : ℕ → R) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    {d : ℕ} (hd : d ≠ 0) (hs : d.primeFactors ⊆ S) :
    (∏ p ∈ S, if p ∣ d then F p else 1) = ∏ p ∈ d.primeFactors, F p := by
  rw [← Finset.prod_filter]
  congr 1
  ext p
  constructor
  · intro h
    obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p hpS, hpd, hd⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨hs h, Nat.dvd_of_mem_primeFactors h⟩

theorem covarianceDiscriminantWeight_intCast {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    covarianceDiscriminantWeight p (a : ZMod p) (b : ZMod p) =
      jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) p := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp only [covarianceDiscriminantWeight, legendreSym, Int.cast_mul,
    Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]

theorem covarianceDiscriminantWeight_sq {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ZMod p) :
    covarianceDiscriminantWeight p a b ^ 2 = cubicGood a b := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  have h16 : (-16 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]
    convert pow_ne_zero 4 h2 using 1 <;> norm_num
  unfold covarianceDiscriminantWeight cubicGood
  by_cases hz : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · simp [hz]
  · rw [if_neg hz, quadraticChar_sq_one (mul_ne_zero h16 hz)]

/-- The integer coprimality indicator equals the product of the actual
good-reduction indicators for a squarefree set of high primes. -/
theorem covariance_good_indicator_prime_product (a b : ℤ) {g : ℕ}
    (hg : Squarefree g) (hg3 : ∀ p ∈ g.primeFactors, 3 < p) :
    (if (-16 * (4 * a ^ 3 + 27 * b ^ 2)).gcd g = 1 then (1 : ℤ) else 0) =
      ∏ p : ↥g.primeFactors,
        letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        cubicGood (a : ZMod p.val) (b : ZMod p.val) := by
  rw [← jacobiSym_square_eq_coprime_indicator _ hg.ne_zero,
    jacobiSym_squarefree_prime_product _ hg, ← Finset.prod_pow,
    ← Finset.prod_coe_sort g.primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  rw [← covarianceDiscriminantWeight_intCast,
    covarianceDiscriminantWeight_sq (hg3 p.val p.property)]

noncomputable def covarianceHighResidueWeight (p : Nat.Primes) (q g : ℕ)
    (a b : ZMod p.val) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (if p.val ∣ q then (covarianceDiscriminantWeight p.val a b : ℝ) else 1) *
    (if p.val ∣ g then (cubicGood a b : ℝ) else 1)

theorem covarianceHighResidueWeight_intCast (p : Nat.Primes) (hp : 3 < p.val)
    (q g : ℕ) (a b : ℤ) :
    covarianceHighResidueWeight p q g (a : ZMod p.val) (b : ZMod p.val) =
      (if p.val ∣ q then (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) p.val : ℝ) else 1) *
        (if p.val ∣ g then (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) p.val : ℝ) ^ 2 else 1) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  unfold covarianceHighResidueWeight
  rw [← covarianceDiscriminantWeight_sq hp, covarianceDiscriminantWeight_intCast]
  simp only [Int.cast_pow]

theorem covariance_discriminant_residue_product (a b : ℤ) {q g : ℕ}
    (hq : Squarefree q) (hg : Squarefree g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hp3 : ∀ p ∈ S, 3 < p)
    (hqS : q.primeFactors ⊆ S) (hgS : g.primeFactors ⊆ S) :
    (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) q : ℝ) *
      (if (-16 * (4 * a ^ 3 + 27 * b ^ 2)).gcd g = 1 then (1 : ℝ) else 0) =
        ∏ p : ↥S, covarianceHighResidueWeight ⟨p.val, hp p.val p.property⟩ q g
          (a : ZMod p.val) (b : ZMod p.val) := by
  have hmask : (if (-16 * (4 * a ^ 3 + 27 * b ^ 2)).gcd g = 1 then (1 : ℝ) else 0) =
      (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) g : ℝ) ^ 2 := by
    exact_mod_cast (jacobiSym_square_eq_coprime_indicator
      (-16 * (4 * a ^ 3 + 27 * b ^ 2)) hg.ne_zero).symm
  rw [hmask, jacobiSym_squarefree_prime_product _ hq,
    jacobiSym_squarefree_prime_product _ hg]
  simp only [Int.cast_prod]
  rw [← Finset.prod_pow]
  rw [← prime_product_extend_divisibility
      (fun p => (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) p : ℝ)) S hp hq.ne_zero hqS,
    ← prime_product_extend_divisibility
      (fun p => (jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) p : ℝ) ^ 2) S hp hg.ne_zero hgS,
    ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
  apply Finset.prod_congr rfl
  intro p hmem
  exact (covarianceHighResidueWeight_intCast ⟨p.val, hp p.val p.property⟩
    (hp3 p.val p.property) q g a b).symm

#print axioms jacobiSym_finset_product
#print axioms jacobiSym_squarefree_prime_product
#print axioms prime_product_extend_divisibility
#print axioms covarianceDiscriminantWeight_intCast
#print axioms covarianceDiscriminantWeight_sq
#print axioms covariance_good_indicator_prime_product
#print axioms covarianceHighResidueWeight
#print axioms covarianceHighResidueWeight_intCast
#print axioms covariance_discriminant_residue_product

end EllipticFirstMoment
