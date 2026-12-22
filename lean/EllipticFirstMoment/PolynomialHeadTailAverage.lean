import EllipticFirstMoment.PolynomialDyadicSummation

set_option autoImplicit false

/-!
# Exact separation of the actual head and nontrivial tails

The original squarefree support is the disjoint union of {1} and the
actual nontrivial tails. At r = 1 the first polynomial gives its original
head coefficient, and the square retains both cutoffs and the conjugate
coefficient. Absolute lattice summability justifies the same identities
for the original normalized averages. Only the classical Hasse input is
used in that summability; no moment estimate is assumed.

Development source awaiting compilation and axiom audit.
-/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical SchwartzMap ComplexConjugate

theorem one_not_mem_polynomialNontrivialTails (K h : ℕ) :
    1 ∉ polynomialNontrivialTails K h := by
  simp [polynomialNontrivialTails]

theorem polynomial_full_tail_support_eq_insert {K h : ℕ}
    (hh : 1 ≤ h) (hhK : h ≤ K) :
    (Finset.Icc 1 K).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
      h.Coprime r ∧ h * r ≤ K) = insert 1 (polynomialNontrivialTails K h) := by
  ext r
  constructor
  · intro hr
    obtain ⟨hrI, hsf, h6, hc, hcut⟩ := Finset.mem_filter.mp hr
    by_cases hr1 : r = 1
    · exact Finset.mem_insert.mpr (Or.inl hr1)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hrI).2⟩,
        hsf, h6, hc, hcut⟩
      have := (Finset.mem_Icc.mp hrI).1
      omega
  · intro hr
    rcases Finset.mem_insert.mp hr with hr1 | hr
    · subst r
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, hh.trans hhK⟩,
        by simp, by simp, by simp, by simpa using hhK⟩
    · obtain ⟨hrI, hp⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hrI).1; omega,
          (Finset.mem_Icc.mp hrI).2⟩, hp⟩

theorem formalHeadPolynomialBlock_full_eq_head_add_tail
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) {h : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) :
    formalHeadPolynomialBlock a b N α h
      ((Finset.Icc 1 N).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
        h.Coprime r ∧ h * r ≤ N)) =
      α h * (formalCoefficient0 a b h : ℂ) / (Real.sqrt h : ℂ) +
        formalHeadPolynomialBlock a b N α h (polynomialNontrivialTails N h) := by
  rw [polynomial_full_tail_support_eq_insert hh hhN]
  unfold formalHeadPolynomialBlock
  rw [Finset.sum_insert (one_not_mem_polynomialNontrivialTails N h)]
  simp only [mul_one, if_pos hhN]

theorem formalAllocationPolynomialBlock_singleton
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) (h : ℕ) (z : ℕ × ℕ) :
    formalAllocationPolynomialBlock a b N α h z {1} =
      if z.1 ≤ N ∧ z.2 ≤ N then
        α z.1 * conj (α z.2) *
          ((formalCoefficient0 a b z.1 * formalCoefficient0 a b z.2 : ℝ) : ℂ) /
            (Real.sqrt h : ℂ) else 0 := by
  simp [formalAllocationPolynomialBlock]

theorem formalAllocationPolynomialBlock_full_eq_singleton_add_tail
    (a b : ℤ) (N K : ℕ) (α : ℕ → ℂ) {h : ℕ}
    (hh : 1 ≤ h) (hhK : h ≤ K) (z : ℕ × ℕ) :
    formalAllocationPolynomialBlock a b N α h z
      ((Finset.Icc 1 K).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
        h.Coprime r ∧ h * r ≤ K)) =
      formalAllocationPolynomialBlock a b N α h z {1} +
        formalAllocationPolynomialBlock a b N α h z (polynomialNontrivialTails K h) := by
  rw [polynomial_full_tail_support_eq_insert hh hhK]
  unfold formalAllocationPolynomialBlock
  rw [Finset.sum_insert (one_not_mem_polynomialNontrivialTails K h), Finset.sum_singleton]

theorem formalAllocationPolynomialBlock_singleton_sum
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) (h : ℕ) :
    (∑ z ∈ h.divisorsAntidiagonal, formalAllocationPolynomialBlock a b N α h z {1}) =
      formalPolynomialProductBlock a b N α h := by
  unfold formalPolynomialProductBlock
  apply Finset.sum_congr rfl
  intro z hz
  exact formalAllocationPolynomialBlock_singleton a b N α h z

/-- Both parts retain the original first-polynomial cutoff. -/
theorem formalWeightedPolynomial_eq_head_add_nontrivial_blocks
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    formalWeightedPolynomial a b N α = formalPolynomialHeadContribution a b N α +
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialBlock a b N α h (polynomialNontrivialTails N h) := by
  rw [formalWeightedPolynomial_eq_head_blocks]
  calc
    _ = ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        (α h * (formalCoefficient0 a b h : ℂ) / (Real.sqrt h : ℂ) +
          formalHeadPolynomialBlock a b N α h (polynomialNontrivialTails N h)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      exact formalHeadPolynomialBlock_full_eq_head_add_tail a b N α hhI.1 hhI.2
    _ = _ := by rw [Finset.sum_add_distrib]; rfl

/-- The singleton tail in the square reconstructs the original product
block, with both individual cutoffs and its conjugate phase. -/
theorem formalWeightedPolynomial_square_eq_head_add_nontrivial_blocks
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      formalPolynomialSquareHeadContribution a b N α +
        ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
          ∑ z ∈ h.divisorsAntidiagonal,
            formalAllocationPolynomialBlock a b N α h z (polynomialNontrivialTails (N ^ 2) h) := by
  rw [formalWeightedPolynomial_square_eq_allocation_blocks]
  calc
    _ = ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        (formalPolynomialProductBlock a b N α h +
          ∑ z ∈ h.divisorsAntidiagonal,
            formalAllocationPolynomialBlock a b N α h z (polynomialNontrivialTails (N ^ 2) h)) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      calc
        _ = ∑ z ∈ h.divisorsAntidiagonal,
            (formalAllocationPolynomialBlock a b N α h z {1} +
              formalAllocationPolynomialBlock a b N α h z
                (polynomialNontrivialTails (N ^ 2) h)) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact formalAllocationPolynomialBlock_full_eq_singleton_add_tail
            a b N (N ^ 2) α hhI.1 hhI.2 z
        _ = _ := by
          rw [Finset.sum_add_distrib, formalAllocationPolynomialBlock_singleton_sum]
    _ = _ := by rw [Finset.sum_add_distrib]; rfl

/-- The complete first average is separated using actual absolute
summability, not a formal interchange of nonconvergent sums. -/
theorem formalPolynomialAverage_eq_head_add_nontrivial_averages
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialAverage w A B N α =
      (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalPolynomialHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ) +
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h) := by
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let F : ℕ → ℤ × ℤ → ℂ := fun h n =>
    w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      formalHeadPolynomialBlock n.1 n.2 N α h (polynomialNontrivialTails N h)
  have hs (h : ℕ) : Summable (F h) :=
    formalHeadPolynomialBlock_lattice_summable hH w A B hA hB N α h _
  have htail : Summable (fun n => ∑ h ∈ H, F h n) := summable_sum (fun h _ => hs h)
  have hpoint (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalWeightedPolynomial n.1 n.2 N α =
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalPolynomialHeadContribution n.1 n.2 N α +
          ∑ h ∈ H, F h n := by
    rw [formalWeightedPolynomial_eq_head_add_nontrivial_blocks, mul_add, Finset.mul_sum]
  have hhead : Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalPolynomialHeadContribution n.1 n.2 N α) := by
    have hs' := (formalWeightedPolynomial_lattice_summable hH w A B hA hB N α).sub htail
    simpa only [hpoint, add_sub_cancel_right] using hs'
  unfold formalPolynomialAverage
  simp_rw [hpoint]
  rw [hhead.tsum_add htail, add_div, Summable.tsum_finsetSum (fun h _ => hs h),
    Finset.sum_div] <;> rfl

theorem formalPolynomialSquareAverage_eq_head_add_nontrivial_averages
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialSquareAverage w A B N α =
      (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalPolynomialSquareHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ) +
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ z ∈ h.divisorsAntidiagonal, formalAllocationPolynomialAverage w A B N α h z
          (polynomialNontrivialTails (N ^ 2) h) := by
  let H : Finset ℕ := (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1)
  let F : ℕ → (ℕ × ℕ) → (ℤ × ℤ) → ℂ := fun h z n =>
    w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      formalAllocationPolynomialBlock n.1 n.2 N α h z (polynomialNontrivialTails (N ^ 2) h)
  have hs (h : ℕ) (z : ℕ × ℕ) : Summable (F h z) :=
    formalAllocationPolynomialBlock_lattice_summable hH w A B hA hB N α h z _
  have hinner (h : ℕ) : Summable (fun n => ∑ z ∈ h.divisorsAntidiagonal, F h z n) :=
    summable_sum (fun z _ => hs h z)
  have htail : Summable (fun n => ∑ h ∈ H, ∑ z ∈ h.divisorsAntidiagonal, F h z n) :=
    summable_sum (fun h _ => hinner h)
  have hpoint (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ) =
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalPolynomialSquareHeadContribution n.1 n.2 N α +
          ∑ h ∈ H, ∑ z ∈ h.divisorsAntidiagonal, F h z n := by
    rw [formalWeightedPolynomial_square_eq_head_add_nontrivial_blocks, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.mul_sum]
  have hhead : Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalPolynomialSquareHeadContribution n.1 n.2 N α) := by
    have hs' := (formalWeightedPolynomial_square_lattice_summable hH w A B hA hB N α).sub htail
    simpa only [hpoint, add_sub_cancel_right] using hs'
  unfold formalPolynomialSquareAverage
  simp_rw [hpoint]
  rw [hhead.tsum_add htail, add_div,
    Summable.tsum_finsetSum (fun h _ => hinner h), Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [Summable.tsum_finsetSum (fun z _ => hs h z), Finset.sum_div] <;> rfl

#print axioms one_not_mem_polynomialNontrivialTails
#print axioms polynomial_full_tail_support_eq_insert
#print axioms formalHeadPolynomialBlock_full_eq_head_add_tail
#print axioms formalAllocationPolynomialBlock_singleton
#print axioms formalAllocationPolynomialBlock_full_eq_singleton_add_tail
#print axioms formalAllocationPolynomialBlock_singleton_sum
#print axioms formalWeightedPolynomial_eq_head_add_nontrivial_blocks
#print axioms formalWeightedPolynomial_square_eq_head_add_nontrivial_blocks
#print axioms formalPolynomialAverage_eq_head_add_nontrivial_averages
#print axioms formalPolynomialSquareAverage_eq_head_add_nontrivial_averages

end EllipticFirstMoment
