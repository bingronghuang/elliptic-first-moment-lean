import EllipticFirstMoment.ActualFirstMomentUpper

set_option autoImplicit false

/-! The actual height family is empty below height four. This extends
the proved upper endpoint to every positive real height, as required
when removing large scaling factors in bridge:large-v-central.
Source awaiting compilation and printed-axiom review. -/

namespace EllipticFirstMoment

theorem ShortModel.four_le_height_of_nonsingular (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) : 4 ≤ E.height := by
  by_cases ha : E.a = 0
  · have hb : E.b ≠ 0 := by
      intro hb
      apply hΔ
      simp only [ShortModel.discriminant, ha, hb, zero_pow (by decide : 3 ≠ 0),
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have habs : 1 ≤ |E.b| := by have := abs_pos.mpr hb; omega
    have hsq : 1 ≤ E.b ^ 2 := by nlinarith [sq_abs E.b]
    exact (by nlinarith : 4 ≤ 27 * E.b ^ 2).trans (le_max_right _ _)
  · have habs : 1 ≤ |E.a| := by have := abs_pos.mpr ha; omega
    have hsq : 1 ≤ |E.a| ^ 2 := by nlinarith
    have hcube : 1 ≤ |E.a| ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr habs) (sq_nonneg |E.a|)]
    exact (by nlinarith : 4 ≤ 4 * |E.a| ^ 3).trans (le_max_left _ _)

theorem heightFamily_eq_empty_of_lt_four {X : ℝ} (hX : X < 4) :
    heightFamily X = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro E hE
  have hfamily := (mem_heightFamily X E).mp hE
  have hmin : (4 : ℝ) ≤ E.height := by
    exact_mod_cast E.four_le_height_of_nonsingular hfamily.1
  exact (not_le_of_gt hX) (hmin.trans hfamily.2.2)

theorem actualCentralMoment_zero_of_lt_four {X : ℝ} (hX : X < 4) :
    centralMoment ellipticCentralValue X = 0 := by
  simp only [centralMoment, heightFamily_eq_empty_of_lt_four hX, Finset.sum_empty]

/-- The actual independent upper bound, including the terminal small
height scales. The same seven classical inputs remain explicit. -/
theorem actual_first_moment_upper_bound_all_positive_heights
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := actual_first_moment_upper_bound
    poisson hMS hH hcond hAFE hFE hN hε
  refine ⟨C, hC, ?_⟩
  intro X hX
  by_cases hX2 : 2 ≤ X
  · exact hbound X hX2
  · rw [actualCentralMoment_zero_of_lt_four (by linarith)]
    positivity

#print axioms ShortModel.four_le_height_of_nonsingular
#print axioms heightFamily_eq_empty_of_lt_four
#print axioms actualCentralMoment_zero_of_lt_four
#print axioms actual_first_moment_upper_bound_all_positive_heights

end EllipticFirstMoment
