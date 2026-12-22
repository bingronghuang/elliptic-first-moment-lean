import EllipticFirstMoment.FormalCentralValue
import EllipticFirstMoment.FullFormalModelDeletion

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The canonical raw central value and its actual formal smoothing AFE

The complex formal smoothing polynomial with alpha=1 is the real
exponential series of the full formal coefficients. The canonical
primitive model and scaling integer are supplied by the proved unique
primitive normalization, not by a caller's identification hypothesis.

On nonsingular models primitive at two and three, the all-index
coefficient deletion identity therefore applies to the original model.
It gives both the exact finite smoothing decomposition and the deleted
AFE for rawFormalCentralValue, with the actual conductor and root number.

The coefficient identification uses no analytic input. The series step
uses the named Hasse input for convergence; the AFE additionally uses the
already named actual functional equation and Young asymmetric AFE. No
central nonnegativity or first-moment estimate is needed. The zero mask
and singular models are not asserted to satisfy this nonsingular AFE.
Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The two series have identical terms, including the zero index.
This equality itself does not require a convergence assumption. -/
theorem formalSmoothedPolynomial_eq_ofReal_series (a b : ℤ) (T : ℝ) :
    formalSmoothedPolynomial a b (fun _ => 1) T =
      (EulerDeletion.curveExponentialSeries (formalCoefficient0 a b) T : ℂ) := by
  rw [EulerDeletion.curveExponentialSeries_eq_tsum_nat, Complex.ofReal_tsum]
  unfold formalSmoothedPolynomial
  apply tsum_congr
  intro n
  simp only [formalTwistedCentralCoefficient, EulerDeletion.exponentialSummand,
    Complex.ofReal_mul, Complex.ofReal_div, mul_one]

theorem formalSmoothedPolynomial_im_zero (a b : ℤ) (T : ℝ) :
    (formalSmoothedPolynomial a b (fun _ => 1) T).im = 0 := by
  rw [formalSmoothedPolynomial_eq_ofReal_series]
  exact Complex.ofReal_im _

/-- The canonical version of the complete scaled coefficient identity.
The two coordinates of the original model are reconstructed by
primitiveModel_spec before the proved deletion theorem is applied. -/
theorem canonical_formalCoefficient0_eq_deleted_actual
    (E : ShortModel) (hΔ : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree)
    (n : ℕ) :
    let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
    let v := ShortModel.primitiveScale ⟨E, hΔ⟩
    formalCoefficient0 E.a E.b n =
      EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
        (fun p => primeCubicGood p.val E₀.a E₀.b)
        (normalizedActualCoefficient E₀.curve) n := by
  let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
  let v := ShortModel.primitiveScale ⟨E, hΔ⟩
  have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
  have hv6 := ShortModel.primitiveScale_coprime_six ⟨E, hΔ⟩ h23
  have ha : E.a = (v : ℤ) ^ 4 * E₀.a := congrArg ShortModel.a hs.2.2
  have hb : E.b = (v : ℤ) ^ 6 * E₀.b := congrArg ShortModel.b hs.2.2
  change formalCoefficient0 E.a E.b n =
    EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
      (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
      (fun p => primeCubicGood p.val E₀.a E₀.b)
      (normalizedActualCoefficient E₀.curve) n
  rw [ha, hb]
  exact formalCoefficient0_scale_eq_deleted_actual E₀ hs.1 hs.2.1 hv6 n

/-- The original formal smoothing series, decomposed over exactly
rad(v)^2. The coefficient is rho(d)/sqrt(d), and the actual original-curve
smoothing length is U/d. Absolute convergence is supplied by Hasse. -/
theorem canonical_formalSmoothedPolynomial_eq_deleted_sum
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree)
    {U : ℝ} (hU : 0 < U) :
    let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
    let v := ShortModel.primitiveScale ⟨E, hΔ⟩
    formalSmoothedPolynomial E.a E.b (fun _ => 1) U =
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        ((EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
          (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d : ℝ) : ℂ) *
          actualSmoothedPolynomial E₀ (fun _ => 1) (U / d) := by
  let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
  let v := ShortModel.primitiveScale ⟨E, hΔ⟩
  have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
  have hfun : formalCoefficient0 E.a E.b =
      EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
        (fun p => primeCubicGood p.val E₀.a E₀.b)
        (normalizedActualCoefficient E₀.curve) :=
    funext (canonical_formalCoefficient0_eq_deleted_actual E hΔ h23)
  change formalSmoothedPolynomial E.a E.b (fun _ => 1) U =
    ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
      ((EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
        (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d : ℝ) : ℂ) *
        actualSmoothedPolynomial E₀ (fun _ => 1) (U / d)
  rw [formalSmoothedPolynomial_eq_ofReal_series, hfun,
    EulerDeletion.deletedDirichletCoeff_series_eq_scaled (EulerDeletion.primeLabel v)
      (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
      (fun p => primeCubicGood p.val E₀.a E₀.b)
      (normalizedActualCoefficient E₀.curve) hU 1 1
      (normalizedActualCoefficient_central_growth hH E₀ hs.1 hs.2.1),
    EulerDeletion.primeLabels_squareProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Complex.ofReal_mul, actualSmoothedPolynomial_eq_ofReal_series]

/-- The real deleted AFE for the actual canonical raw central value.
The first term is the complete formal coefficient series of E itself;
the finite dual sum uses the actual primitive curve and N*d/U. -/
theorem rawFormalCentralValue_deleted_AFE_real
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree)
    {U : ℝ} (hU : 0 < U) :
    let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
    let v := ShortModel.primitiveScale ⟨E, hΔ⟩
    rawFormalCentralValue E =
      EulerDeletion.curveExponentialSeries (formalCoefficient0 E.a E.b) U +
      (ellipticFERootNumber E₀.curve).re *
        (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          (EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
            (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
            (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d) *
          EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E₀.curve)
            ((ellipticFEConductor E₀.curve : ℝ) * d / U)) := by
  let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
  let v := ShortModel.primitiveScale ⟨E, hΔ⟩
  have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
  have hv6 := ShortModel.primitiveScale_coprime_six ⟨E, hΔ⟩ h23
  have ha : E.a = (v : ℤ) ^ 4 * E₀.a := congrArg ShortModel.a hs.2.2
  have hb : E.b = (v : ℤ) ^ 6 * E₀.b := congrArg ShortModel.b hs.2.2
  have hraw : rawFormalCentralValue E =
      modelDeletionCenter E₀ v * ellipticCentralValue E₀.curve := by
    simp only [rawFormalCentralValue, dite_eq_left hΔ, ite_eq_left h23]
    rfl
  have hscaled := formalCoefficient0_scaled_deleted_AFE hAFE hFE hH
    E₀ hs.1 hs.2.1 hv6 hU
  rw [← ha, ← hb] at hscaled
  rw [hraw]
  exact hscaled

/-- The manuscript's smoothing AFE in the actual complex polynomial
notation. The functional equation's proved sign property identifies the
real root number appearing in the real AFE with its complex value. -/
theorem rawFormalCentralValue_deleted_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree)
    {U : ℝ} (hU : 0 < U) :
    let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
    let v := ShortModel.primitiveScale ⟨E, hΔ⟩
    (rawFormalCentralValue E : ℂ) =
      formalSmoothedPolynomial E.a E.b (fun _ => 1) U +
      ellipticFERootNumber E₀.curve *
        (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
            (fun p => primeCubicCoeff p.val E₀.a E₀.b 1)
            (fun p => primeCubicGood p.val E₀.a E₀.b) d / Real.sqrt d : ℝ) : ℂ) *
          actualSmoothedPolynomial E₀ (fun _ => 1)
            ((ellipticFEConductor E₀.curve : ℝ) * d / U)) := by
  let E₀ := ShortModel.primitiveModel ⟨E, hΔ⟩
  have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
  have hspec := ellipticFEConductor_spec (hFE E₀.curve (E₀.curve_isElliptic hs.2.1))
  have hroot : ((ellipticFERootNumber E₀.curve).re : ℂ) =
      ellipticFERootNumber E₀.curve := by
    rcases hspec.sign with he | he <;> rw [he] <;> norm_num
  dsimp only [E₀] at hroot
  have hc := congrArg (fun x : ℝ => (x : ℂ))
    (rawFormalCentralValue_deleted_AFE_real hAFE hFE hH E hΔ h23 hU)
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    formalSmoothedPolynomial_eq_ofReal_series,
    actualSmoothedPolynomial_eq_ofReal_series, hroot] using hc

#print axioms formalSmoothedPolynomial_eq_ofReal_series
#print axioms formalSmoothedPolynomial_im_zero
#print axioms canonical_formalCoefficient0_eq_deleted_actual
#print axioms canonical_formalSmoothedPolynomial_eq_deleted_sum
#print axioms rawFormalCentralValue_deleted_AFE_real
#print axioms rawFormalCentralValue_deleted_AFE

end EllipticFirstMoment
