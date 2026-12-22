import EllipticFirstMoment.ClassicalPositiveMeanInput
import EllipticFirstMoment.ActualPrimitiveTransfer

set_option autoImplicit false

namespace EllipticFirstMoment

open scoped BigOperators

noncomputable def deletionWeightProduct (v : ℕ) : ℝ :=
  ∏ p ∈ v.primeFactors, EulerDeletion.deletionWeight p

theorem deletionWeightProduct_nonneg (v : ℕ) : 0 ≤ deletionWeightProduct v := by
  exact Finset.prod_nonneg (fun p _ => EulerDeletion.deletionWeight_nonneg p)

theorem deletionWeightProduct_eq (v : ℕ) :
    deletionWeightProduct v = ∏ p : EulerDeletion.DeletionPrime v,
      (1 + 2 / Real.sqrt (EulerDeletion.primeLabel v p) +
        1 / (EulerDeletion.primeLabel v p : ℝ)) := by
  simp only [deletionWeightProduct, EulerDeletion.deletionWeight,
    EulerDeletion.DeletionPrime, EulerDeletion.primeLabel]
  exact (Finset.prod_coe_sort v.primeFactors
    (fun p : ℕ => (1 + 2 / Real.sqrt p + 1 / (p : ℝ)))).symm

theorem deletion_perturbation_bound {p : ℕ} (hp : p.Prime) :
    0 ≤ 2 / Real.sqrt p + 1 / (p : ℝ) ∧
      2 / Real.sqrt p + 1 / (p : ℝ) ≤ 3 / (p : ℝ) ^ (1 / 2 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) := by simpa using Real.sqrt_le_sqrt hp1
  have hs : Real.sqrt (p : ℝ) ≤ p := by
    have := Real.sq_sqrt hp0.le
    nlinarith
  have hi : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
    (div_le_div_iff₀ hp0 hs0).mpr (by simpa using hs)
  constructor
  · positivity
  · rw [← Real.sqrt_eq_rpow]
    calc
      2 / Real.sqrt p + 1 / (p : ℝ) ≤ 2 / Real.sqrt p + 1 / Real.sqrt p :=
        add_le_add le_rfl hi
      _ = 3 / Real.sqrt p := by ring

/-- The manuscript's actual deletion product has linear mean. Only a
generic classical prime-product summation theorem is external. -/
theorem deletionWeightProduct_mean (hMean : ClassicalPrimeProductMeanInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ S : Finset ℕ,
      (∀ v ∈ S, 0 < v ∧ (v : ℝ) ≤ W) →
      (∑ v ∈ S, deletionWeightProduct v) ≤ C * W := by
  obtain ⟨C, hC, hb⟩ := hMean
    (fun p => 2 / Real.sqrt p + 1 / (p : ℝ)) (1 / 2) 3
    (by norm_num) (by norm_num) (fun p hp => deletion_perturbation_bound hp)
  refine ⟨C, hC, ?_⟩
  intro W hW S hS
  simpa only [deletionWeightProduct, EulerDeletion.deletionWeight, add_assoc] using hb W hW S hS

theorem deletionWeightProduct_tail (hMean : ClassicalPrimeProductMeanInput)
    (hAbel : ClassicalPositiveAbelTailInput) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ S : Finset ℕ,
      (∀ v ∈ S, W < (v : ℝ)) →
      (∑ v ∈ S, deletionWeightProduct v / (v : ℝ) ^ s) ≤ C * W ^ (1 - s) :=
  hAbel deletionWeightProduct deletionWeightProduct_nonneg
    (deletionWeightProduct_mean hMean) s hs

theorem deletionWeightProduct_tail_ten (hMean : ClassicalPrimeProductMeanInput)
    (hAbel : ClassicalPositiveAbelTailInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ S : Finset ℕ,
      (∀ v ∈ S, W < (v : ℝ)) →
      (∑ v ∈ S, deletionWeightProduct v / (v : ℝ) ^ 10) ≤ C * W ^ (-9 : ℝ) := by
  simpa only [Real.rpow_ofNat, show (1 : ℝ) - 10 = -9 by norm_num] using
    (deletionWeightProduct_tail hMean hAbel (s := 10) (by norm_num))

#print axioms deletionWeightProduct_mean
#print axioms deletionWeightProduct_tail
#print axioms deletionWeightProduct_tail_ten

end EllipticFirstMoment
