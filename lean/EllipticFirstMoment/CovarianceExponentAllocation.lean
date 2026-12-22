import EllipticFirstMoment.CovarianceActualLocalCases
import EllipticFirstMoment.FactorizationExponentBox

set_option autoImplicit false

/-! Actual integer pairs embed in the mixed local exponent space: four
exponents at the fixed 2,3 block and two at each large prime. The complete
average is first identified by CRT, before any absolute values or enlarged
ranges. The allocation estimate retains arbitrary nonnegative local
weights, so the central and weighted first-moment applications share the
same proved reindexing. Development draft awaiting coordinated build. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def covarianceExponentType (P : Finset ℕ) : Option ↥P → Type
  | none => (ℕ × ℕ) × (ℕ × ℕ)
  | some _ => ℕ × ℕ

noncomputable def covarianceExponentVector (P : Finset ℕ) (mn : ℕ × ℕ) :
    (i : Option ↥P) → covarianceExponentType P i
  | none => ((mn.1.factorization 2, mn.2.factorization 2),
      (mn.1.factorization 3, mn.2.factorization 3))
  | some p => (mn.1.factorization p.val, mn.2.factorization p.val)

noncomputable def covarianceExponentLocalAverage (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (q g : ℕ) :
    (i : Option ↥P) → covarianceExponentType P i → ℝ
  | none, e => (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
      covarianceSmallResiduePair e.1 e.2 a b) / (covarianceSmallModulus : ℝ) ^ 2
  | some p, e =>
      letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
      covarianceActualPrimeAverage p.val q g e

theorem prime_support_subset_two_three_high {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    n.primeFactors ⊆ insert 2 (insert 3 P) := by
  intro p hp
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP p hp (by omega)))

theorem covarianceExponentVector_injOn (T : Finset (ℕ × ℕ)) (P : Finset ℕ)
    (hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P)) :
    Set.InjOn (covarianceExponentVector P) (T : Set (ℕ × ℕ)) := by
  intro mn hmn uv huv he
  have hfirst := congrArg Prod.fst (congrFun he none)
  have hsecond := congrArg Prod.snd (congrFun he none)
  change (mn.1.factorization 2, mn.2.factorization 2) =
    (uv.1.factorization 2, uv.2.factorization 2) at hfirst
  change (mn.1.factorization 3, mn.2.factorization 3) =
    (uv.1.factorization 3, uv.2.factorization 3) at hsecond
  apply factorizationPairOn_injOn T (insert 2 (insert 3 P)) hT
    (fun v hv => ⟨prime_support_subset_two_three_high P (hP v hv).1,
      prime_support_subset_two_three_high P (hP v hv).2⟩) hmn huv
  funext p
  obtain hp2 | hp3 | hpP := by
    simpa only [Finset.mem_insert] using p.property
  · simpa only [factorizationPairOn, hp2] using hfirst
  · simpa only [factorizationPairOn, hp3] using hsecond
  · exact congrFun he (some ⟨p.val, hpP⟩)

theorem covariance_complete_average_eq_exponent_product {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P) :
    covarianceActualCompleteAverage P hp m n q g =
      ∏ i : Option ↥P, covarianceExponentLocalAverage P hp q g i
        (covarianceExponentVector P (m, n) i) := by
  rw [Fintype.prod_option]
  exact covariance_actual_complete_average_eq hm hn hq hg P hp hp3 hmP hnP hqP hgP

/-- The original finite index set, including any independent cutoffs,
is retained on the left. Its actual local images determine the enlarged
ranges on the right. This statement does not assume a factored estimate. -/
theorem covariance_complete_weighted_allocation_le {q g : ℕ}
    (hq : Squarefree q) (hg : Squarefree g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P)
    (T : Finset (ℕ × ℕ)) (hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P))
    (w : (i : Option ↥P) → covarianceExponentType P i → ℝ)
    (hw : ∀ i e, 0 ≤ w i e) :
    (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| *
      ∏ i : Option ↥P, w i (covarianceExponentVector P mn i)) ≤
        ∏ i : Option ↥P,
          ∑ e ∈ T.image (fun mn => covarianceExponentVector P mn i),
            |covarianceExponentLocalAverage P hp q g i e| * w i e := by
  have he (mn : ℕ × ℕ) (hmn : mn ∈ T) :=
    covariance_complete_average_eq_exponent_product (hT mn hmn).1 (hT mn hmn).2
      hq hg P hp hp3 (hP mn hmn).1 (hP mn hmn).2 hqP hgP
  calc
    _ = ∑ mn ∈ T, ∏ i : Option ↥P,
        |covarianceExponentLocalAverage P hp q g i (covarianceExponentVector P mn i)| *
          w i (covarianceExponentVector P mn i) := by
      apply Finset.sum_congr rfl
      intro mn hmn
      rw [he mn hmn, Finset.abs_prod, Finset.prod_mul_distrib]
    _ ≤ _ := finite_injective_allocation_sum_le T (covarianceExponentVector P)
      (covarianceExponentVector_injOn T P hT hP)
      (fun i e => |covarianceExponentLocalAverage P hp q g i e| * w i e)
      (fun i e => mul_nonneg (abs_nonneg _) (hw i e))

#print axioms covarianceExponentType
#print axioms covarianceExponentVector
#print axioms covarianceExponentLocalAverage
#print axioms prime_support_subset_two_three_high
#print axioms covarianceExponentVector_injOn
#print axioms covariance_complete_average_eq_exponent_product
#print axioms covariance_complete_weighted_allocation_le

end EllipticFirstMoment
