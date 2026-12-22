import EllipticFirstMoment.RawFormalCentralAFE
import EllipticFirstMoment.RawSmoothedFirstMoment

set_option autoImplicit false

/-!
# The actual weighted raw AFE before primitive-scale reindexing

The dual is the explicit canonical primitive-curve expression, with its
actual root number, conductor, and finite Euler-deletion coefficients.
The small-prime zero mask and the singular zero convention are proved
compatible with the formal smoothing polynomial. Compact support gives
a genuine finite model sum before the AFE is summed.

The final inequality keeps the signed formal first mean intact and takes
absolute values only in the dual term. Its inputs are the named classical
AFE, functional equation, Hasse bound and central nonnegativity; no bound
for either model mean is assumed. Primitive-scale reindexing and bounds
for the displayed dual sum are subsequent steps.

Development source awaiting compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem formalSmoothedPolynomial_eq_zero_of_not_primitiveAtTwoThree
    (E : ShortModel) (h23 : ¬ E.PrimitiveAtTwoThree) (α : ℕ → ℂ) (U : ℝ) :
    formalSmoothedPolynomial E.a E.b α U = 0 := by
  have hκ : SmallPrime.smallKappa E.a E.b = 0 := if_neg h23
  simp only [formalSmoothedPolynomial, formalTwistedCentralCoefficient,
    formalCoefficient0_eq_zero_of_smallKappa_zero E.a E.b hκ,
    Complex.ofReal_zero, zero_div, zero_mul, tsum_zero]

/-- The actual dual expression, with zero on the two excluded cases. -/
noncomputable def rawDeletedDualTerm (E : ShortModel) (U : ℝ) : ℂ :=
  if hΔ : E.discriminant ≠ 0 then
    if E.PrimitiveAtTwoThree then
      let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
      let v := ShortModel.primitiveScale ⟨E, hΔ⟩
      ellipticFERootNumber E₀.curve *
        (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
            (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
            (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d : ℝ) : ℂ) *
          actualSmoothedPolynomial E₀ (fun _ => 1)
            ((ellipticFEConductor E₀.curve : ℝ) * d / U))
    else 0
  else 0

theorem rawFormalCentralValue_AFE_all_models
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (E : ShortModel) {U : ℝ} (hU : 0 < U) :
    (rawFormalCentralValue E : ℂ) =
      (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b (fun _ => 1) U else 0) +
        rawDeletedDualTerm E U := by
  by_cases hΔ : E.discriminant ≠ 0
  · by_cases h23 : E.PrimitiveAtTwoThree
    · simpa only [if_pos hΔ, rawDeletedDualTerm, dite_eq_left hΔ, ite_eq_left h23] using
        rawFormalCentralValue_deleted_AFE hAFE hFE hH E hΔ h23 hU
    · simp only [if_pos hΔ, rawFormalCentralValue, rawDeletedDualTerm,
        dite_eq_left hΔ, ite_eq_right h23,
        formalSmoothedPolynomial_eq_zero_of_not_primitiveAtTwoThree E h23,
        Complex.ofReal_zero, zero_add]
  · simp only [if_neg hΔ, rawFormalCentralValue, rawDeletedDualTerm,
      dite_eq_right hΔ, Complex.ofReal_zero, zero_add]

theorem weighted_rawFormalCentralValue_complex_hasSum
    (w : 𝓢(ℝ × ℝ, ℂ)) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {X : ℝ} (hX : 0 < X) :
    HasSum (fun E : ShortModel =>
      ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ))
      (∑ E ∈ RawSmoothedFirstMoment.nonsingularSupport w hc X hX,
        ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ)) := by
  have he (E : ShortModel) :
      (if E.discriminant ≠ 0 then (rawFormalCentralValue E : ℂ) else 0) =
        (rawFormalCentralValue E : ℂ) := by
    by_cases hΔ : E.discriminant ≠ 0
    · exact if_pos hΔ
    · simp only [if_neg hΔ, rawFormalCentralValue, dite_eq_right hΔ, Complex.ofReal_zero]
  simpa only [he] using RawSmoothedFirstMoment.weighted_hasSum w hc hX
    (fun E => (rawFormalCentralValue E : ℂ))

/-- Summing the AFE in the original model coordinates. The formal first
mean is not replaced by the sum of absolute values of individual curves. -/
theorem weighted_rawFormalCentralValue_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X U : ℝ}
    (hX : 0 < X) (hU : 0 < U) :
    (∑' E : ShortModel,
      ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ)) =
      (∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b (fun _ => 1) U else 0)) +
      ∑ E ∈ RawSmoothedFirstMoment.nonsingularSupport w hc X hX,
        ActualCompactUpper.heightModelWeight w X E * rawDeletedDualTerm E U := by
  rw [(weighted_rawFormalCentralValue_complex_hasSum w hc hX).tsum_eq,
    RawSmoothedFirstMoment.weighted_tsum w hc hX]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  have hΔ := ((RawSmoothedFirstMoment.mem_nonsingularSupport w hc hX E).mp hE).2
  rw [rawFormalCentralValue_AFE_all_models hAFE hFE hH E hU, if_pos hΔ, mul_add]

/-- The real weighted sum is the real part of the actual complex sum.
This equality does not need the weight to be real. -/
theorem weighted_rawFormalCentralValue_re_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {X : ℝ} (hX : 0 < X) :
    (∑' E : ShortModel,
      ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ)).re =
      ∑' E : ShortModel,
        (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E := by
  rw [Complex.re_tsum (weighted_rawFormalCentralValue_complex_hasSum w hc hX).summable]
  apply tsum_congr
  intro E
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Removing the actual root number by its proved sign property. -/
theorem rawDeletedDualTerm_norm_le
    (hFE : EllipticFunctionalEquationInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree) (U : ℝ) :
    let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
    let v := ShortModel.primitiveScale ⟨E, hΔ⟩
    ‖rawDeletedDualTerm E U‖ ≤
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        |EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
          (fun p => primeCubicGood p.val E₀.a E₀.b) d| / Real.sqrt d *
        ‖actualSmoothedPolynomial E₀ (fun _ => 1)
          ((ellipticFEConductor E₀.curve : ℝ) * d / U)‖ := by
  let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
  have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
  have hspec := ellipticFEConductor_spec (hFE E₀.curve (E₀.curve_isElliptic hs.2.1))
  have hroot : ‖ellipticFERootNumber E₀.curve‖ = 1 := by
    rcases hspec.sign with he | he <;> rw [he] <;> norm_num
  dsimp only [E₀] at hroot
  simp only [rawDeletedDualTerm, dite_eq_left hΔ, ite_eq_left h23, norm_mul, hroot, one_mul]
  calc
    _ ≤ ∑ d ∈ (EulerDeletion.radical (ShortModel.primitiveScale ⟨E, hΔ⟩) ^ 2).divisors,
        ‖((EulerDeletion.deletionCoeff
          (EulerDeletion.primeLabel (ShortModel.primitiveScale ⟨E, hΔ⟩))
          (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
          (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d : ℝ) : ℂ) *
          actualSmoothedPolynomial E₀ (fun _ => 1)
            ((ellipticFEConductor E₀.curve : ℝ) * d / U)‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg (d : ℝ)), E₀]

/-- The actual central moment is reduced to the signed formal first
mean and the explicit canonical dual sum. This is an identity/positivity
step, not a claimed bound for the remaining dual sum. -/
theorem actual_centralMoment_le_formal_first_mean_add_dual
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {X U : ℝ} (hX : 0 < X) (hU : 0 < U)
    (hcover : ∀ E ∈ heightFamily X, 1 ≤ (ActualCompactUpper.heightModelWeight w X E).re) :
    centralMoment ellipticCentralValue X ≤
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b (fun _ => 1) U else 0)‖ +
      ∑ E ∈ RawSmoothedFirstMoment.nonsingularSupport w hc X hX,
        (ActualCompactUpper.heightModelWeight w X E).re * ‖rawDeletedDualTerm E U‖ := by
  have hnorm (E : ShortModel) : ‖ActualCompactUpper.heightModelWeight w X E‖ =
      (ActualCompactUpper.heightModelWeight w X E).re := by
    change ‖w _‖ = (w _).re
    conv_lhs => rw [hw]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
  calc
    _ ≤ ∑' E : ShortModel,
        (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E :=
      (actual_centralMoment_positive_enlargement hH hN w hc hw0 hX hcover).2
    _ = (∑' E : ShortModel,
        ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ)).re :=
      (weighted_rawFormalCentralValue_re_tsum w hc hX).symm
    _ ≤ ‖∑' E : ShortModel,
        ActualCompactUpper.heightModelWeight w X E * (rawFormalCentralValue E : ℂ)‖ :=
      Complex.re_le_norm _
    _ ≤ _ := by
      rw [weighted_rawFormalCentralValue_AFE hAFE hFE hH w hc hX hU]
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ E ∈ RawSmoothedFirstMoment.nonsingularSupport w hc X hX,
            ‖ActualCompactUpper.heightModelWeight w X E * rawDeletedDualTerm E U‖ :=
          norm_sum_le _ _
        _ = _ := by simp only [norm_mul, hnorm]

#print axioms formalSmoothedPolynomial_eq_zero_of_not_primitiveAtTwoThree
#print axioms rawDeletedDualTerm
#print axioms rawFormalCentralValue_AFE_all_models
#print axioms weighted_rawFormalCentralValue_complex_hasSum
#print axioms weighted_rawFormalCentralValue_AFE
#print axioms weighted_rawFormalCentralValue_re_tsum
#print axioms rawDeletedDualTerm_norm_le
#print axioms actual_centralMoment_le_formal_first_mean_add_dual

end EllipticFirstMoment
