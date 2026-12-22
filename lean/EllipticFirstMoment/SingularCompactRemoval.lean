import EllipticFirstMoment.CompactModelWeight
import EllipticFirstMoment.SingularPolynomialRemoval

set_option autoImplicit false

/-! Singular removal for the manuscript's actual compact weight and all
integer models. Finite support, the support-height comparison and the
AB normalization are proved, not parameters. Draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem compact_singular_formalPolynomial_tsum {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (N : ℕ) (α : ℕ → ℂ) :
    (∑' E : ShortModel, scaledModelWeight w X E *
      (if E.discriminant = 0 then formalWeightedPolynomial E.a E.b N α else 0)) =
      ∑ E ∈ (scaledModelWeightSupport w hc X hX).filter (fun E => E.discriminant = 0),
        scaledModelWeight w X E * formalWeightedPolynomial E.a E.b N α := by
  classical
  rw [scaledModelWeight_mul_tsum hc hX, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp

/-- Full all-integer-model version of the singular removal estimate.
The fixed weight determines the constants before every height, cutoff
and bounded coefficient sequence. No support/height bound is assumed. -/
theorem compact_singular_formalPolynomial_normalized (hH : PrimeCubicHasseInput)
    {w : ℝ × ℝ → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖∑' E : ShortModel, scaledModelWeight w X E *
        (if E.discriminant = 0 then formalWeightedPolynomial E.a E.b N α else 0)‖ /
          (X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ)) ≤
        C * X ^ (-2 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 + η) := by
  classical
  obtain ⟨K, W₀, hK, hW₀, hcontrol⟩ := compact_scaledModelWeightSupport_control hw hc
  obtain ⟨C, hC, hbound⟩ := singular_formalPolynomial_normalized hH hη hK.le hW₀.le
  refine ⟨C, hC, ?_⟩
  intro X hX N hN α hα
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  rw [model_scales_product hX0, compact_singular_formalPolynomial_tsum hc hX0]
  apply hbound X hX N hN
    ((scaledModelWeightSupport w hc X hX0).filter (fun E => E.discriminant = 0))
  · intro E hE
    obtain ⟨hmem, hΔ⟩ := Finset.mem_filter.mp hE
    exact ⟨hΔ, (hcontrol X hX0).2 E hmem⟩
  · intro E hE
    exact (hcontrol X hX0).1 E
  · exact hα

theorem compact_formalPolynomial_deletion_identity {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (N : ℕ) (α : ℕ → ℂ) :
    (∑' E : ShortModel, scaledModelWeight w X E * formalWeightedPolynomial E.a E.b N α) -
      (∑' E : ShortModel, scaledModelWeight w X E *
        (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b N α else 0)) =
      ∑' E : ShortModel, scaledModelWeight w X E *
        (if E.discriminant = 0 then formalWeightedPolynomial E.a E.b N α else 0) := by
  classical
  rw [scaledModelWeight_mul_tsum hc hX, scaledModelWeight_mul_tsum hc hX,
    scaledModelWeight_mul_tsum hc hX, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  by_cases hΔ : E.discriminant = 0 <;> simp [hΔ]

#print axioms compact_singular_formalPolynomial_tsum
#print axioms compact_singular_formalPolynomial_normalized
#print axioms compact_formalPolynomial_deletion_identity

end EllipticFirstMoment
