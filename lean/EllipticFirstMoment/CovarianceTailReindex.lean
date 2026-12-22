import EllipticFirstMoment.CovarianceTailAllocation
import EllipticFirstMoment.PolynomialSquareReindex

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Exact outer regrouping of the actual covariance tail

The head and remaining squarefree variable are the canonical factors of
the original product index. Their finite image is used as the exact
support; no additional arithmetic pairs are inserted into the signed
sum. Multiplication is the proved inverse on this image. Both original
individual cutoffs stay inside covarianceAllocatedTailBlock.

The tail support satisfies all hypotheses of CovarianceTailPeriodic.
This file supplies the exact reindexing, not the later bounds for the
sums over heads and dyadic tail ranges. Development source awaiting the
root-controlled compiler and printed-axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covarianceHeadTail (ell t : ℕ) : ℕ × ℕ :=
  (covariancePeriodicHead ell t, covarianceRemainingSquarefree ell t)

noncomputable def covarianceHeadTailPairs (ell K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 K).image (covarianceHeadTail ell)

theorem covarianceHeadTail_product (ell : ℕ) {t : ℕ} (ht : 0 < t) :
    (covarianceHeadTail ell t).1 * (covarianceHeadTail ell t).2 = t :=
  covariance_head_tail_product ell ht

theorem covarianceHeadTailPairs_spec {ell K : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ covarianceHeadTailPairs ell K) :
    z.1 ∈ Finset.Icc 1 K ∧ z.2 ∈ Finset.Icc 1 K ∧ z.1 * z.2 ≤ K ∧
      covarianceHeadTail ell (z.1 * z.2) = z ∧ squarefreePart z.1 ∣ ell ∧
      Squarefree z.2 ∧ z.2.Coprime 6 ∧ z.1.Coprime z.2 ∧ ell.Coprime z.2 := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  have ht0 : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
  have htK := (Finset.mem_Icc.mp ht).2
  have he := covariance_head_tail_product ell ht0
  have hh0 := covariancePeriodicHead_pos ell t
  have hr0 := covarianceRemainingSquarefree_pos ell t
  have hhK : covariancePeriodicHead ell t ≤ K :=
    (Nat.le_of_dvd ht0 ⟨covarianceRemainingSquarefree ell t, he.symm⟩).trans htK
  have hrK : covarianceRemainingSquarefree ell t ≤ K :=
    (Nat.le_of_dvd ht0 ⟨covariancePeriodicHead ell t, he.symm.trans (mul_comm _ _)⟩).trans htK
  change covariancePeriodicHead ell t ∈ Finset.Icc 1 K ∧
    covarianceRemainingSquarefree ell t ∈ Finset.Icc 1 K ∧
    covariancePeriodicHead ell t * covarianceRemainingSquarefree ell t ≤ K ∧
    covarianceHeadTail ell (covariancePeriodicHead ell t * covarianceRemainingSquarefree ell t) =
      covarianceHeadTail ell t ∧ _
  exact ⟨Finset.mem_Icc.mpr ⟨hh0, hhK⟩, Finset.mem_Icc.mpr ⟨hr0, hrK⟩,
    he.symm ▸ htK, congrArg (covarianceHeadTail ell) he,
    covariancePeriodicHead_squarefreePart_dvd ell t,
    covarianceRemainingSquarefree_squarefree ell t,
    covarianceRemainingSquarefree_coprime_six ell ht0,
    covariance_head_coprime_remaining ell ht0,
    (covarianceRemainingSquarefree_coprime_ell ell t).symm⟩

theorem sum_by_covariance_head_tail {R : Type*} [AddCommMonoid R]
    (ell K : ℕ) (F : ℕ → R) :
    (∑ t ∈ Finset.Icc 1 K, F t) =
      ∑ z ∈ covarianceHeadTailPairs ell K, F (z.1 * z.2) := by
  apply Finset.sum_nbij (covarianceHeadTail ell)
  · exact fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩
  · intro t ht u hu he
    have ht0 : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
    have hu0 : 0 < u := by have := (Finset.mem_Icc.mp hu).1; omega
    have hprod := congrArg (fun z : ℕ × ℕ => z.1 * z.2) he
    simpa only [covarianceHeadTail_product ell ht0,
      covarianceHeadTail_product ell hu0] using hprod
  · intro z hz
    exact Finset.mem_image.mp hz
  · intro t ht
    have ht0 : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
    exact congrArg F (covarianceHeadTail_product ell ht0).symm

theorem sum_covarianceHeadTailPairs {R : Type*} [AddCommMonoid R]
    (ell K : ℕ) (F : ℕ × ℕ → R) :
    (∑ z ∈ covarianceHeadTailPairs ell K, F z) =
      ∑ h ∈ Finset.Icc 1 K,
        ∑ r ∈ (Finset.Icc 1 K).filter (fun r => (h, r) ∈ covarianceHeadTailPairs ell K),
          F (h, r) := by
  have he : ((Finset.Icc 1 K).product (Finset.Icc 1 K)).filter
      (fun z => z ∈ covarianceHeadTailPairs ell K) = covarianceHeadTailPairs ell K := by
    ext z
    constructor
    · exact fun hz => (Finset.mem_filter.mp hz).2
    · intro hz
      have hs := covarianceHeadTailPairs_spec hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.1, hs.2.1⟩, hz⟩
  calc
    _ = ∑ z ∈ ((Finset.Icc 1 K).product (Finset.Icc 1 K)).filter
        (fun z => z ∈ covarianceHeadTailPairs ell K), F z := by rw [he]
    _ = _ := by
      simp only [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]

/-- The exact tail set at a fixed head. Its membership is independent of
the model and of both coefficient sequences. -/
noncomputable def covarianceTailIndices (ell K h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun r => 1 < r ∧ (h, r) ∈ covarianceHeadTailPairs ell K)

theorem covarianceTailIndices_spec {ell K h r : ℕ}
    (hr : r ∈ covarianceTailIndices ell K h) :
    1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ ell.Coprime r ∧
      h * r ≤ K ∧ squarefreePart h ∣ ell := by
  have hmem := (Finset.mem_filter.mp hr).2
  have hs := covarianceHeadTailPairs_spec hmem.2
  exact ⟨hmem.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2,
    hs.2.2.1, hs.2.2.2.2.1⟩

theorem sum_covariance_tail_by_head {R : Type*} [AddCommMonoid R]
    (ell K : ℕ) (F : ℕ → R) :
    (∑ t ∈ Finset.Icc 1 K, if ¬ squarefreePart t ∣ ell then F t else 0) =
      ∑ h ∈ Finset.Icc 1 K, ∑ r ∈ covarianceTailIndices ell K h, F (h * r) := by
  rw [sum_by_covariance_head_tail]
  have hcond {z : ℕ × ℕ} (hz : z ∈ covarianceHeadTailPairs ell K) :
      (¬ squarefreePart (z.1 * z.2) ∣ ell) ↔ 1 < z.2 := by
    have he := congrArg Prod.snd (covarianceHeadTailPairs_spec hz).2.2.2.1
    change covarianceRemainingSquarefree ell (z.1 * z.2) = z.2 at he
    rw [← covarianceRemainingSquarefree_gt_one_iff, he]
  calc
    _ = ∑ z ∈ covarianceHeadTailPairs ell K, if 1 < z.2 then F (z.1 * z.2) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [hcond hz]
    _ = ∑ h ∈ Finset.Icc 1 K,
        ∑ r ∈ (Finset.Icc 1 K).filter (fun r => (h, r) ∈ covarianceHeadTailPairs ell K),
          if 1 < r then F (h * r) else 0 := sum_covarianceHeadTailPairs ell K _
    _ = _ := by
      simp only [covarianceTailIndices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hpair : (h, r) ∈ covarianceHeadTailPairs ell K <;>
        by_cases hr1 : 1 < r <;> simp [hpair, hr1]

theorem covarianceAllocatedTailBlock_sum_singletons (a b : ℤ)
    (N d₁ d₂ q g : ℕ) (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) :
    (∑ r ∈ R, covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z {r}) =
      covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z R := by
  simp only [covarianceAllocatedTailBlock, Finset.sum_singleton]

/-- The complete nontrivial-squarefree branch of the original pair
square, with both individual cutoffs and all phases unchanged. -/
theorem covariance_tail_pair_sum_eq_allocated (a b : ℤ)
    (N ell d₁ d₂ q g : ℕ) (β bcoef : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if ¬ squarefreePart (m * n) ∣ ell then
        covarianceComplexPairWeight β bcoef d₁ d₂ m n *
          (covarianceModelPairFactor a b m n q g : ℂ) else 0) =
      ∑ h ∈ Finset.Icc 1 (N ^ 2), ∑ z ∈ h.divisorsAntidiagonal,
        covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z
          (covarianceTailIndices ell (N ^ 2) h) := by
  let F : ℕ → ℂ := fun k =>
    ∑ v ∈ k.divisorsAntidiagonal,
      if v.1 ≤ N ∧ v.2 ≤ N then
        covarianceComplexPairWeight β bcoef d₁ d₂ v.1 v.2 *
          (covarianceModelPairFactor a b v.1 v.2 q g : ℂ) else 0
  have hprod :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if ¬ squarefreePart (m * n) ∣ ell then
          covarianceComplexPairWeight β bcoef d₁ d₂ m n *
            (covarianceModelPairFactor a b m n q g : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 (N ^ 2), if ¬ squarefreePart k ∣ ell then F k else 0 := by
    rw [sum_pair_box_by_product N (fun z =>
      if ¬ squarefreePart (z.1 * z.2) ∣ ell then
        covarianceComplexPairWeight β bcoef d₁ d₂ z.1 z.2 *
          (covarianceModelPairFactor a b z.1 z.2 q g : ℂ) else 0)]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases htail : ¬ squarefreePart k ∣ ell
    · rw [if_pos htail]
      apply Finset.sum_congr rfl
      intro v hv
      have he := (Nat.mem_divisorsAntidiagonal.mp hv).1
      simp only [he, if_pos htail]
    · rw [if_neg htail]
      apply Finset.sum_eq_zero
      intro v hv
      have he := (Nat.mem_divisorsAntidiagonal.mp hv).1
      simp only [he, if_neg htail, ite_self]
  rw [hprod, sum_covariance_tail_by_head]
  apply Finset.sum_congr rfl
  intro h hh
  calc
    _ = ∑ r ∈ covarianceTailIndices ell (N ^ 2) h,
        ∑ z ∈ h.divisorsAntidiagonal,
          covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z {r} := by
      apply Finset.sum_congr rfl
      intro r hr
      exact covariance_product_pair_sum_eq_allocated a b N d₁ d₂ q g β bcoef
        (covarianceTailIndices_spec hr).2.2.2.1
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      exact covarianceAllocatedTailBlock_sum_singletons a b N d₁ d₂ q g β bcoef z _

#print axioms covarianceHeadTail
#print axioms covarianceHeadTailPairs
#print axioms covarianceHeadTail_product
#print axioms covarianceHeadTailPairs_spec
#print axioms sum_by_covariance_head_tail
#print axioms sum_covarianceHeadTailPairs
#print axioms covarianceTailIndices
#print axioms covarianceTailIndices_spec
#print axioms sum_covariance_tail_by_head
#print axioms covarianceAllocatedTailBlock_sum_singletons
#print axioms covariance_tail_pair_sum_eq_allocated

end EllipticFirstMoment
