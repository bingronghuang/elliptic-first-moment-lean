import EllipticFirstMoment.LongTwistSupport
import EllipticFirstMoment.LongPowerfulCompletion
import EllipticFirstMoment.PolynomialHeadTailAverage

set_option autoImplicit false

/-!
# The full actual twisted finite polynomial and its two branches

The same discriminant mask is retained in the full integer mean, the
r=1 contribution, and every nontrivial tail. Absolute summability
justifies the finite-head interchange. This identity is the direct
connection between the powerful completion and the long periodic bounds.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def primeTwistedPolynomialAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (d N : ℕ) (β : ℕ → ℂ) : ℂ :=
  (∑' z : ℤ × ℤ, w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalWeightedPolynomial z.1 z.2 N (twistCoefficientPhase d β) else 0)) /
        ((A * B : ℝ) : ℂ)

theorem primeTwistedPolynomialAverage_eq_head_add_nontrivial
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (d N : ℕ) (β : ℕ → ℂ) :
    primeTwistedPolynomialAverage w A B d N β =
      primeTwistedHeadAverage w A B d β
        ((Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)) +
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        twistGoodHeadAverage w A B d N (twistCoefficientPhase d β) h
          (polynomialNontrivialTails N h) := by
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let α := twistCoefficientPhase d β
  let F : ℕ → ℤ × ℤ → ℂ := fun h z => w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalHeadPolynomialBlock z.1 z.2 N α h (polynomialNontrivialTails N h) else 0)
  let G : ℤ × ℤ → ℂ := fun z => w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalPolynomialHeadContribution z.1 z.2 N α else 0)
  have hs (h : ℕ) : Summable (F h) :=
    twistGoodHeadBlock_lattice_summable hH w A B hA hB d N α h _
  have htail : Summable (fun z => ∑ h ∈ H, F h z) := summable_sum (fun h _ => hs h)
  have hpoint (z : ℤ × ℤ) :
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
        (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
          formalWeightedPolynomial z.1 z.2 N α else 0) =
      G z + ∑ h ∈ H, F h z := by
    dsimp only [F, G]
    by_cases hg : ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)
    · simp only [if_pos hg]
      rw [formalWeightedPolynomial_eq_head_add_nontrivial_blocks, mul_add, Finset.mul_sum]
    · simp only [if_neg hg, mul_zero, Finset.sum_const_zero, add_zero]
  have hfull : Summable (fun z : ℤ × ℤ =>
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
        (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
          formalWeightedPolynomial z.1 z.2 N α else 0)) := by
    have hs' := formalWeightedPolynomial_lattice_summable hH w A B hA hB N α
    refine (hs'.indicator
      {z : ℤ × ℤ | ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)}).congr ?_
    intro z
    simp only [Set.indicator_apply, Set.mem_setOf_eq, mul_ite, mul_zero]
  have hhead : Summable G := by
    have hb := hfull.sub htail
    simpa only [hpoint, add_sub_cancel_right] using hb
  have hG : (∑' z : ℤ × ℤ, G z) / ((A * B : ℝ) : ℂ) =
      primeTwistedHeadAverage w A B d β H := by
    unfold primeTwistedHeadAverage
    congr 1
    apply tsum_congr
    intro z
    dsimp only [G, formalPolynomialHeadContribution, α, twistCoefficientPhase, H]
    by_cases hg : ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)
    · simp only [if_pos hg]
    · simp only [if_neg hg, mul_zero, zero_div, Finset.sum_const_zero]
  unfold primeTwistedPolynomialAverage
  change (∑' z : ℤ × ℤ, w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalWeightedPolynomial z.1 z.2 N α else 0)) / ((A * B : ℝ) : ℂ) = _
  simp_rw [hpoint]
  rw [hhead.tsum_add htail, add_div, hG,
    Summable.tsum_finsetSum (fun h _ => hs h), Finset.sum_div]
  rfl

#print axioms primeTwistedPolynomialAverage
#print axioms primeTwistedPolynomialAverage_eq_head_add_nontrivial

end EllipticFirstMoment
