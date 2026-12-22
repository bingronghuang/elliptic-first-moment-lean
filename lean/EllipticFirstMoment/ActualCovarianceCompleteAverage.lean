import EllipticFirstMoment.CovarianceCoefficientProduct
import EllipticFirstMoment.CovarianceDiscriminantProduct
import EllipticFirstMoment.CompleteAverageCRT
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-! CRT for the actual complete coefficient/discriminant average.
The none index is the fixed modulus 2^7*3^7; some p is the actual high
prime residue field. Primality proves all nonzero instances and pairwise
coprimality. No local-product identity is supplied as an assumption.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def covarianceCRTModulus (S : Finset ℕ) : Option ↥S → ℕ
  | none => covarianceSmallModulus
  | some p => p.val

theorem covarianceCRTModulus_ne_zero (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (i : Option ↥S) : covarianceCRTModulus S i ≠ 0 := by
  cases i with
  | none => exact NeZero.ne covarianceSmallModulus
  | some p => exact (hp p.val p.property).ne_zero

theorem covarianceCRTProduct_ne_zero (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    (∏ i : Option ↥S, covarianceCRTModulus S i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => covarianceCRTModulus_ne_zero S hp i)

theorem covarianceCRTModulus_pairwise (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hp3 : ∀ p ∈ S, 3 < p) :
    Pairwise (fun i j => (covarianceCRTModulus S i).Coprime (covarianceCRTModulus S j)) := by
  have hc (p : ↥S) : covarianceSmallModulus.Coprime p.val := by
    have h2 : 2 ≠ p.val := by have := hp3 p.val p.property; omega
    have h3 : 3 ≠ p.val := by have := hp3 p.val p.property; omega
    have hc2 := (Nat.coprime_primes Nat.prime_two (hp p.val p.property)).mpr h2
    have hc3 := (Nat.coprime_primes Nat.prime_three (hp p.val p.property)).mpr h3
    exact (hc2.pow_left 7).mul_left (hc3.pow_left 7)
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some p => exact hc p
  | some p =>
      cases j with
      | none => exact (hc p).symm
      | some q =>
          apply (Nat.coprime_primes (hp p.val p.property) (hp q.val q.property)).mpr
          intro he
          exact hij (congrArg some (Subtype.ext he))

theorem covarianceCRTProduct_eq (S : Finset ℕ) :
    (∏ i : Option ↥S, covarianceCRTModulus S i) =
      covarianceSmallModulus * ∏ p ∈ S, p := by
  rw [Fintype.prod_option]
  exact congrArg (covarianceSmallModulus * ·) (Finset.prod_coe_sort S (fun p => p))

noncomputable def covarianceActualLocalFunction (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (m n q g : ℕ) :
    (i : Option ↥S) → ZMod (covarianceCRTModulus S i) →
      ZMod (covarianceCRTModulus S i) → ℝ
  | none => covarianceSmallResiduePair (m.factorization 2, n.factorization 2)
      (m.factorization 3, n.factorization 3)
  | some p => fun a b =>
      covarianceHighResidueWeight ⟨p.val, hp p.val p.property⟩ q g a b *
        covariancePrimePairCoefficient ⟨p.val, hp p.val p.property⟩
          (m.factorization p.val, n.factorization p.val) a b

theorem covariance_actual_local_product (a b : ℤ) {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hp3 : ∀ p ∈ S, 3 < p)
    (hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S)
    (hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S)
    (hqS : q.primeFactors ⊆ S) (hgS : g.primeFactors ⊆ S) :
    (formalCoefficient0 a b m * formalCoefficient0 a b n) *
      ((jacobiSym (-16 * (4 * a ^ 3 + 27 * b ^ 2)) q : ℝ) *
        (if (-16 * (4 * a ^ 3 + 27 * b ^ 2)).gcd g = 1 then 1 else 0)) =
      ∏ i : Option ↥S, covarianceActualLocalFunction S hp m n q g i
        (a : ZMod (covarianceCRTModulus S i)) (b : ZMod (covarianceCRTModulus S i)) := by
  rw [formalCoefficient0_pair_residue_product a b hm hn S hp hp3 hmS hnS,
    covariance_discriminant_residue_product a b hq hg S hp hp3 hqS hgS,
    Fintype.prod_option]
  simp only [covarianceCRTModulus, covarianceActualLocalFunction]
  rw [← covarianceSmallResiduePair_intCast (m.factorization 2, n.factorization 2)
    (m.factorization 3, n.factorization 3) a b]
  rw [Finset.prod_mul_distrib]
  rw [← mul_assoc]
  convert mul_right_comm (G := ℝ) _ _ _ using 1
  all_goals first | rfl | congr 1

/-- A complete average of the actual global objects, evaluated on integer
representatives of the full modulus. The primality hypotheses construct
the finite ZMod instances, and are not estimates for this average. -/
noncomputable def covarianceActualCompleteAverage (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (m n q g : ℕ) : ℝ := by
  letI : NeZero (∏ i : Option ↥S, covarianceCRTModulus S i) :=
    ⟨covarianceCRTProduct_ne_zero S hp⟩
  exact (∑ a : ZMod (∏ i : Option ↥S, covarianceCRTModulus S i),
    ∑ b : ZMod (∏ i : Option ↥S, covarianceCRTModulus S i),
      (formalCoefficient0 a.val b.val m * formalCoefficient0 a.val b.val n) *
        ((jacobiSym (-16 * (4 * (a.val : ℤ) ^ 3 + 27 * (b.val : ℤ) ^ 2)) q : ℝ) *
          (if (-16 * (4 * (a.val : ℤ) ^ 3 + 27 * (b.val : ℤ) ^ 2)).gcd g = 1
            then 1 else 0))) / ((∏ i : Option ↥S, covarianceCRTModulus S i : ℕ) : ℝ) ^ 2

/-- Exact instantiation of CRT with both coefficient indices and the
actual discriminant character and common-prime indicator. -/
theorem covariance_actual_complete_average_eq {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hp3 : ∀ p ∈ S, 3 < p)
    (hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S)
    (hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S)
    (hqS : q.primeFactors ⊆ S) (hgS : g.primeFactors ⊆ S) :
    covarianceActualCompleteAverage S hp m n q g =
      (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        covarianceSmallResiduePair (m.factorization 2, n.factorization 2)
          (m.factorization 3, n.factorization 3) a b) / (covarianceSmallModulus : ℝ) ^ 2 *
      ∏ p : ↥S,
        (letI : NeZero p.val := ⟨(hp p.val p.property).ne_zero⟩
        (∑ a : ZMod p.val, ∑ b : ZMod p.val,
          covarianceHighResidueWeight ⟨p.val, hp p.val p.property⟩ q g a b *
            covariancePrimePairCoefficient ⟨p.val, hp p.val p.property⟩
              (m.factorization p.val, n.factorization p.val) a b) / (p.val : ℝ) ^ 2) := by
  letI : ∀ i : Option ↥S, NeZero (covarianceCRTModulus S i) :=
    fun i => ⟨covarianceCRTModulus_ne_zero S hp i⟩
  letI : NeZero (∏ i : Option ↥S, covarianceCRTModulus S i) :=
    ⟨covarianceCRTProduct_ne_zero S hp⟩
  have hpoint (a b : ZMod (∏ i : Option ↥S, covarianceCRTModulus S i)) :=
    covariance_actual_local_product (a.val : ℤ) (b.val : ℤ)
      hm hn hq hg S hp hp3 hmS hnS hqS hgS
  have he : covarianceActualCompleteAverage S hp m n q g =
      (∑ a : ZMod (∏ i : Option ↥S, covarianceCRTModulus S i),
        ∑ b : ZMod (∏ i : Option ↥S, covarianceCRTModulus S i),
          ∏ i, covarianceActualLocalFunction S hp m n q g i
            (a.val : ZMod (covarianceCRTModulus S i))
            (b.val : ZMod (covarianceCRTModulus S i))) /
        ((∏ i : Option ↥S, covarianceCRTModulus S i : ℕ) : ℝ) ^ 2 := by
    unfold covarianceActualCompleteAverage
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    simpa only [Int.cast_natCast] using hpoint a b
  rw [he, complete_residue_product_average (covarianceCRTModulus S)
    (covarianceCRTModulus_pairwise S hp hp3), Fintype.prod_option]
  rfl

#print axioms covarianceCRTModulus
#print axioms covarianceCRTModulus_ne_zero
#print axioms covarianceCRTProduct_ne_zero
#print axioms covarianceCRTModulus_pairwise
#print axioms covarianceCRTProduct_eq
#print axioms covarianceActualLocalFunction
#print axioms covariance_actual_local_product
#print axioms covarianceActualCompleteAverage
#print axioms covariance_actual_complete_average_eq

end EllipticFirstMoment
