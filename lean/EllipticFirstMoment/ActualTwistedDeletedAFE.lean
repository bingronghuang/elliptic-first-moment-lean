import EllipticFirstMoment.QuadraticTwistDeletion
import EllipticFirstMoment.RawFormalCentralAFE
import EllipticFirstMoment.ActualPrimitiveTransfer

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual deleted twisted AFE and the raw weighted total

The dual term is the concrete finite Euler-deletion sum on the actual
twisted curve. Its first term is the full formal series on the original
raw model. The canonical primitive normalization supplies both the
primitive curve and scaling integer. Coprimality of the scaling integer
with the twist is proved from the raw discriminant condition.

This is bridge:afe and its finite weighted sum. No unsigned main term,
covariance estimate, or bound for the signed dual term is assumed here.
The remaining classical parameters are the named Hasse, asymmetric AFE,
functional-equation, and quadratic-twist inputs. Central nonnegativity
is used only for the separately stated positivity assertion.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The precise signed dual term in bridge:afe. The coefficient rho is
the original-curve reciprocal Euler polynomial; the smoothed series is
on the actual quadratic twist and has length N_E*d^2*k/U. -/
noncomputable def actualTwistedDeletedDual (E : ShortModel) (d v : ℕ) (U : ℝ) : ℂ :=
  (ellipticFERootNumber E.curve *
    (jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d : ℂ)) *
      ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ((ActualDeletedDualBound.modelDeletionCoeff E v k *
          (jacobiSym (k : ℤ) d : ℝ) / Real.sqrt k : ℝ) : ℂ) *
          actualSmoothedPolynomial (E.twist d) (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)

/-- Apply the proved deleted AFE to the primitive twist and transport
the finite deletion coefficients and full formal first term. -/
theorem actual_scaled_twisted_deleted_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (hvd : v.Coprime d)
    {U : ℝ} (hU : 0 < U) :
    ((modelDeletionCenter (E.twist d) v * ellipticCentralValue (E.twist d).curve : ℝ) : ℂ) =
      formalSmoothedPolynomial ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b)
        (fun n => (jacobiSym (n : ℤ) d : ℂ)) U + actualTwistedDeletedDual E d v U := by
  have hEt := E.primitive_twist_prime hE d hd hgood
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  have hspec := ellipticFEConductor_spec
    (hFE (E.twist d).curve ((E.twist d).curve_isElliptic hΔt))
  have hroot : ((ellipticFERootNumber (E.twist d).curve).re : ℂ) =
      ellipticFERootNumber (E.twist d).curve := by
    rcases hspec.sign with he | he <;> rw [he] <;> norm_num
  have hc := congrArg (fun x : ℝ => (x : ℂ))
    (formalCoefficient0_scaled_deleted_AFE hAFE hFE hH (E.twist d) hEt hΔt hv6 hU)
  have hcomplex :
      ((modelDeletionCenter (E.twist d) v * ellipticCentralValue (E.twist d).curve : ℝ) : ℂ) =
        formalSmoothedPolynomial ((v : ℤ) ^ 4 * (E.twist d).a)
          ((v : ℤ) ^ 6 * (E.twist d).b) (fun _ => 1) U +
        ellipticFERootNumber (E.twist d).curve *
          ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
            ((ActualDeletedDualBound.modelDeletionCoeff (E.twist d) v k /
              Real.sqrt k : ℝ) : ℂ) *
              actualSmoothedPolynomial (E.twist d) (fun _ => 1)
                ((ellipticFEConductor (E.twist d).curve : ℝ) * k / U) := by
    simpa only [modelDeletionCenter, ActualDeletedDualBound.modelDeletionCoeff,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      formalSmoothedPolynomial_eq_ofReal_series,
      actualSmoothedPolynomial_eq_ofReal_series, hroot] using hc
  rw [formalSmoothedPolynomial_scaled_prime_twist hTw E hE hΔ hd hd24 hgood hv6 hvd,
    actual_prime_twist_rootNumber hTw hFE E hE hΔ hd hd24 hgood,
    actual_prime_twist_conductor hTw hFE E hE hΔ hd hd24 hgood] at hcomplex
  simp_rw [modelDeletionCoeff_prime_twist hTw E hE hΔ hd hd24 hgood hv6 hvd] at hcomplex
  simpa only [actualTwistedDeletedDual, Nat.cast_mul, Nat.cast_pow] using hcomplex

/-- Positivity concerns the actual deleted central value. It needs no
estimate for either term of the asymmetric functional equation. -/
theorem actual_twisted_deleted_central_nonneg
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (E : ShortModel) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hv6 : v.Coprime 6) :
    0 ≤ modelDeletionCenter (E.twist d) v * ellipticCentralValue (E.twist d).curve := by
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  exact mul_nonneg (modelDeletionCenter_pos hH (E.twist d) hv6).le
    (hN _ ((E.twist d).curve_isElliptic hΔt))

/-- A prime excluded by the original discriminant cannot divide the
canonical scaling integer. No extra coprimality parameter is retained. -/
theorem RawTwistInput.scale_coprime_twist (x : RawTwistInput)
    (hd : x.2.Prime) (hgood : ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) :
    x.representation.v.Coprime x.2 := by
  apply (hd.coprime_iff_not_dvd.mpr ?_).symm
  intro hdv
  have hdvZ : (x.2 : ℤ) ∣ (x.representation.v : ℤ) := by exact_mod_cast hdv
  apply hgood
  rw [x.raw_eq_scale, ShortModel.discriminant_scale]
  exact (dvd_pow hdvZ (by decide : 12 ≠ 0)).mul_right _

/-- The canonical raw-model form of bridge:afe. The coefficients of
the first term are those of the original integral model, while the
central value and finite dual use its actual primitive twist. -/
theorem actual_raw_twisted_deleted_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (x : RawTwistInput) (h23 : x.1.val.PrimitiveAtTwoThree)
    (hd : x.2.Prime) (hd24 : x.2 % 24 = 1)
    (hgood : ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) {U : ℝ} (hU : 0 < U) :
    ((modelDeletionCenter x.output x.representation.v *
      ellipticCentralValue x.output.curve : ℝ) : ℂ) =
      formalSmoothedPolynomial x.1.val.a x.1.val.b
        (fun n => (jacobiSym (n : ℤ) x.2 : ℂ)) U +
      actualTwistedDeletedDual x.representation.model x.2 x.representation.v U := by
  have hs := ShortModel.primitiveModel_spec x.1
  have hv6 := ShortModel.primitiveScale_coprime_six x.1 h23
  have h := actual_scaled_twisted_deleted_AFE hAFE hFE hH hTw x.representation.model
    (v := x.representation.v) hs.1 hs.2.1 hd hd24 (x.primitiveModel_good hgood) hv6
    (x.scale_coprime_twist hd hgood) hU
  have ha : x.1.val.a = (x.representation.v : ℤ) ^ 4 * x.representation.model.a :=
    congrArg ShortModel.a x.raw_eq_scale
  have hb : x.1.val.b = (x.representation.v : ℤ) ^ 6 * x.representation.model.b :=
    congrArg ShortModel.b x.raw_eq_scale
  rw [← ha, ← hb] at h
  exact h

/-- Finite weighted bridge:raw-total equals the unsigned formal sum
plus the same actual signed dual. Taking real parts allows arbitrary
complex-valued weights; the total uses their real parts by definition. -/
theorem actual_rawTwistCentralTotal_eq_formal_add_dual
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (w : ℝ × ℝ → ℂ) (Y : ℝ) (s : Finset RawTwistInput)
    (h23 : ∀ x ∈ s, x.1.val.PrimitiveAtTwoThree)
    (hd : ∀ x ∈ s, x.2.Prime) (hd24 : ∀ x ∈ s, x.2 % 24 = 1)
    (hgood : ∀ x ∈ s, ¬ (x.2 : ℤ) ∣ x.1.val.discriminant)
    {U : ℝ} (hU : 0 < U) :
    rawTwistCentralTotal w Y s =
      (∑ x ∈ s, (scaledModelWeight w Y x.1.val).re *
        (formalSmoothedPolynomial x.1.val.a x.1.val.b
          (fun n => (jacobiSym (n : ℤ) x.2 : ℂ)) U).re) +
      ∑ x ∈ s, (scaledModelWeight w Y x.1.val).re *
        (actualTwistedDeletedDual x.representation.model x.2 x.representation.v U).re := by
  rw [← Finset.sum_add_distrib]
  unfold rawTwistCentralTotal
  apply Finset.sum_congr rfl
  intro x hx
  have h := congrArg Complex.re
    (actual_raw_twisted_deleted_AFE hAFE hFE hH hTw x (h23 x hx)
      (hd x hx) (hd24 x hx) (hgood x hx) hU)
  simp only [Complex.ofReal_re, Complex.add_re] at h
  rw [rawTwistCentralWeight, mul_assoc, h, mul_add]

#print axioms actualTwistedDeletedDual
#print axioms actual_scaled_twisted_deleted_AFE
#print axioms actual_twisted_deleted_central_nonneg
#print axioms RawTwistInput.scale_coprime_twist
#print axioms actual_raw_twisted_deleted_AFE
#print axioms actual_rawTwistCentralTotal_eq_formal_add_dual

end EllipticFirstMoment
