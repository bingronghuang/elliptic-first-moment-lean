import EllipticFirstMoment.ActualVaryingSmoothing
import EllipticFirstMoment.AnalyticCentralReality
import EllipticFirstMoment.FunctionalEquationConductor
import EllipticFirstMoment.DeletedConvolution
import EllipticFirstMoment.DeletionPrimeFact

set_option autoImplicit false

/-!
# The classical AFE on the actual elliptic objects

The only new upstream proposition is Young (2006), Section 1.2,
equation (1), with G=1. It refers to the actual Euler coefficients,
their unique analytic continuation, and a specified actual functional
equation. It contains no family bound or deleted functional equation.

The project proves the identification with its complex smoothing series
and the finite Euler convolution formula. The last theorem is for that
concrete convolution; identifying it with the full formal coefficients
of a scaled nonprimitive model remains a separate step.
-/

namespace EllipticFirstMoment

open scoped BigOperators

/-- Young, PLMS (3) 93 (2006), Section 1.2, equation (1), G=1.
The arithmetic coefficient a_E(n) is normalized by sqrt(n), so the
summand in curveExponentialSeries is a_E(n)/n. The completion modulus
and sign are specified by IsNormalizedEllipticFE, not arbitrary data. -/
def EllipticAsymmetricAFEInput : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (N : ℕ) (ε : ℂ), W.IsElliptic →
    IsNormalizedEllipticFE W N ε →
    EulerDeletion.BaseAFE (N : ℝ) ε.re (ellipticCentralValue W)
      (EulerDeletion.curveExponentialSeries (normalizedActualCoefficient W))

/-- The two existing series definitions agree term by term, including
the zero index, whose denominator convention makes its summand zero. -/
theorem actualSmoothedPolynomial_eq_ofReal_series (E : ShortModel) (T : ℝ) :
    actualSmoothedPolynomial E (fun _ => 1) T =
      (EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E.curve) T : ℂ) := by
  rw [EulerDeletion.curveExponentialSeries_eq_tsum_nat, Complex.ofReal_tsum]
  unfold actualSmoothedPolynomial
  apply tsum_congr
  intro n
  have hden : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_cast
  simp only [EulerDeletion.exponentialSummand, normalizedActualCoefficient_apply,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
    mul_one, div_div, hden]

theorem actualSmoothedPolynomial_im_zero (E : ShortModel) (T : ℝ) :
    (actualSmoothedPolynomial E (fun _ => 1) T).im = 0 := by
  rw [actualSmoothedPolynomial_eq_ofReal_series]
  exact Complex.ofReal_im _

theorem actual_baseAFE (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) :
    EulerDeletion.BaseAFE (ellipticFEConductor E.curve : ℝ)
      (ellipticFERootNumber E.curve).re (ellipticCentralValue E.curve)
      (EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E.curve)) :=
  hAFE E.curve _ _ (E.curve_isElliptic hΔ)
    (ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ)))

/-- The actual central value and both actual smoothing series are used.
No identification hypothesis on any of these objects is retained. -/
theorem actual_asymmetric_AFE (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) {T : ℝ} (hT : 0 < T) :
    (ellipticCentralValue E.curve : ℂ) =
      actualSmoothedPolynomial E (fun _ => 1) T +
        ellipticFERootNumber E.curve *
          actualSmoothedPolynomial E (fun _ => 1) ((ellipticFEConductor E.curve : ℝ) / T) := by
  have hs := ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ))
  have hroot : ((ellipticFERootNumber E.curve).re : ℂ) =
      ellipticFERootNumber E.curve := by
    rcases hs.sign with he | he <;> rw [he] <;> norm_num
  have heq := congrArg (fun x : ℝ => (x : ℂ)) (actual_baseAFE hAFE hFE E hΔ T hT)
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, hroot,
    actualSmoothedPolynomial_eq_ofReal_series] using heq

theorem actual_asymmetric_AFE_norm_bound (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (E : ShortModel)
    (hΔ : E.discriminant ≠ 0) {T : ℝ} (hT : 0 < T) :
    |ellipticCentralValue E.curve| ≤
      ‖actualSmoothedPolynomial E (fun _ => 1) T‖ +
        ‖actualSmoothedPolynomial E (fun _ => 1)
          ((ellipticFEConductor E.curve : ℝ) / T)‖ := by
  have hs := ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ))
  have hroot : ‖ellipticFERootNumber E.curve‖ = 1 := by
    rcases hs.sign with he | he <;> rw [he] <;> norm_num
  calc
    _ = ‖(ellipticCentralValue E.curve : ℂ)‖ := by simp
    _ = ‖actualSmoothedPolynomial E (fun _ => 1) T +
        ellipticFERootNumber E.curve *
          actualSmoothedPolynomial E (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) / T)‖ := by
      rw [actual_asymmetric_AFE hAFE hFE E hΔ hT]
    _ ≤ _ := by
      simpa only [norm_mul, hroot, one_mul] using
        (norm_add_le (actualSmoothedPolynomial E (fun _ => 1) T)
          (ellipticFERootNumber E.curve * actualSmoothedPolynomial E (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) / T)))

theorem normalizedActualCoefficient_central_growth (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (n : ℕ) :
    |normalizedActualCoefficient E.curve (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤
      (1 : ℝ) * ((n : ℝ) + 1) ^ (1 : ℕ) := by
  have h := formalCentralCoefficient_succ_norm_bound hH E.a E.b
    (fun _ => 1) (by intro m; norm_num) n
  simpa only [formalTwistedCentralCoefficient, formalCoefficient0_eq_actual E hE hΔ,
    normalizedActualCoefficient_apply, mul_one, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using h

/-- Euler deletion on the actual coefficient sequence, with the actual
model's explicit cubic local factors at primes greater than three.
The coprimality restriction is the manuscript's scaling range; the
finite-convolution algebra itself does not require that restriction.
The complete formal scaled-model identification is not assumed here. -/
theorem actual_deleted_convolution_AFE (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (v : ℕ) (_hv6 : v.Coprime 6) {U : ℝ} (hU : 0 < U) :
    EulerDeletion.deletionCenter (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E.a E.b 1)
        (fun p => primeCubicGood p.val E.a E.b) * ellipticCentralValue E.curve =
      EulerDeletion.curveExponentialSeries
        (EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b)
          (normalizedActualCoefficient E.curve)) U +
      (ellipticFERootNumber E.curve).re *
        (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          (EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
            (fun p => primeCubicCoeff p.val E.a E.b 1)
            (fun p => primeCubicGood p.val E.a E.b) d / Real.sqrt d) *
          EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E.curve)
            ((ellipticFEConductor E.curve : ℝ) * d / U)) := by
  simpa only [EulerDeletion.primeLabels_squareProduct] using
    EulerDeletion.deleted_AFE_convolution (EulerDeletion.primeLabel v)
      (fun p => primeCubicCoeff p.val E.a E.b 1)
      (fun p => primeCubicGood p.val E.a E.b)
      (normalizedActualCoefficient E.curve) (EulerDeletion.primeLabel_pos v)
      hU (actual_baseAFE hAFE hFE E hΔ) 1 1
      (normalizedActualCoefficient_central_growth hH E hE hΔ)

#print axioms EllipticAsymmetricAFEInput
#print axioms actualSmoothedPolynomial_eq_ofReal_series
#print axioms actualSmoothedPolynomial_im_zero
#print axioms actual_baseAFE
#print axioms actual_asymmetric_AFE
#print axioms actual_asymmetric_AFE_norm_bound
#print axioms normalizedActualCoefficient_central_growth
#print axioms actual_deleted_convolution_AFE

end EllipticFirstMoment
