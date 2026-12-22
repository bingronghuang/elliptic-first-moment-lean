import EllipticFirstMoment.ActualAFE
import EllipticFirstMoment.PrimitiveTwist
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option autoImplicit false

/-!
# The actual prime quadratic twist in the lower-bound bridge

The one new classical parameter is the ordinary quadratic-twist theorem
on the actual Euler coefficients and normalized functional equation.
Its range is exactly the manuscript's positive prime d=1 mod 24 with
d not dividing the integral model discriminant. The coefficient at zero
is included using the arithmetic-function convention.

Sources: Young, Low-lying zeros of families of elliptic curves, Section 14
(archived arXiv v3, pp. 46--47), for the prime coefficients and conductor;
Silverman, Arithmetic of Elliptic Curves, 2nd ed., Appendix C, Section 16,
pp. 449--451, for the Euler factors and normalized functional equation;
Heath-Brown, The Average Analytic Rank of Elliptic Curves, equation (1.1),
for the root number. The source-to-interface range is recorded separately
in UPSTREAM_QUADRATIC_TWIST_ZH.md. No average, deletion identity, or signed
dual estimate is included in this parameter.

The project proves below the canonical conductor and root identifications,
the actual smoothing-series identification, and the twisted asymmetric AFE.
This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators

/-- The classical twisting theorem, with no family estimate. The input
transports any specified actual functional equation; its modulus and root
are subsequently identified with the canonical ones by proved uniqueness. -/
def EllipticPrimeQuadraticTwistInput : Prop :=
  ∀ (E : ShortModel), E.Primitive → E.discriminant ≠ 0 →
    ∀ (d : ℕ), d.Prime → d % 24 = 1 → ¬ (d : ℤ) ∣ E.discriminant →
      (∀ n : ℕ, (E.twist d).curve.LFunction n =
        E.curve.LFunction n * jacobiSym (n : ℤ) d) ∧
      (∀ (N : ℕ) (ε : ℂ), IsNormalizedEllipticFE E.curve N ε →
        IsNormalizedEllipticFE (E.twist d).curve (N * d ^ 2)
          (ε * (jacobiSym (-(N : ℤ)) d : ℂ)))

theorem actual_prime_twist_functional_equation
    (hTw : EllipticPrimeQuadraticTwistInput) (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    IsNormalizedEllipticFE (E.twist d).curve (ellipticFEConductor E.curve * d ^ 2)
      (ellipticFERootNumber E.curve *
        (jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d : ℂ)) :=
  (hTw E hE hΔ d hd hd24 hgood).2 _ _
    (ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ)))

theorem actual_prime_twist_conductor
    (hTw : EllipticPrimeQuadraticTwistInput) (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    ellipticFEConductor (E.twist d).curve = ellipticFEConductor E.curve * d ^ 2 :=
  ellipticFEConductor_eq_of_FE
    (actual_prime_twist_functional_equation hTw hFE E hE hΔ hd hd24 hgood)

theorem actual_prime_twist_rootNumber
    (hTw : EllipticPrimeQuadraticTwistInput) (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    ellipticFERootNumber (E.twist d).curve = ellipticFERootNumber E.curve *
      (jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d : ℂ) :=
  ellipticFERootNumber_eq_of_FE
    (actual_prime_twist_functional_equation hTw hFE E hE hΔ hd hd24 hgood)

theorem normalizedActualCoefficient_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant)
    (n : ℕ) :
    normalizedActualCoefficient (E.twist d).curve n =
      normalizedActualCoefficient E.curve n * (jacobiSym (n : ℤ) d : ℝ) := by
  simp only [normalizedActualCoefficient_apply, (hTw E hE hΔ d hd hd24 hgood).1 n,
    Int.cast_mul]
  ring

/-- The series use the actual arithmetic coefficients a_E(n)/n.
Termwise equality requires no new convergence hypothesis. -/
theorem actualSmoothedPolynomial_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant)
    (α : ℕ → ℂ) (T : ℝ) :
    actualSmoothedPolynomial (E.twist d) α T =
      actualSmoothedPolynomial E (fun n => α n * (jacobiSym (n : ℤ) d : ℂ)) T := by
  unfold actualSmoothedPolynomial
  apply tsum_congr
  intro n
  rw [(hTw E hE hΔ d hd hd24 hgood).1 n, Int.cast_mul]
  ring

theorem formalCoefficient0_primitive_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant)
    (n : ℕ) :
    formalCoefficient0 (E.twist d).a (E.twist d).b n =
      formalCoefficient0 E.a E.b n * (jacobiSym (n : ℤ) d : ℝ) := by
  have hEt := E.primitive_twist_prime hE d hd hgood
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  rw [formalCoefficient0_eq_actual (E.twist d) hEt hΔt,
    formalCoefficient0_eq_actual E hE hΔ,
    (hTw E hE hΔ d hd hd24 hgood).1 n, Int.cast_mul]
  ring

theorem formalSmoothedPolynomial_primitive_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant)
    (α : ℕ → ℂ) (T : ℝ) :
    formalSmoothedPolynomial (E.twist d).a (E.twist d).b α T =
      formalSmoothedPolynomial E.a E.b (fun n => α n * (jacobiSym (n : ℤ) d : ℂ)) T := by
  have hEt := E.primitive_twist_prime hE d hd hgood
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  rw [formalSmoothedPolynomial_eq_actual (E.twist d) hEt hΔt,
    formalSmoothedPolynomial_eq_actual E hE hΔ]
  exact actualSmoothedPolynomial_prime_twist hTw E hE hΔ hd hd24 hgood α T

/-- The primitive twisted AFE, in the exact normalization of bridge:afe.
The original-curve formal first term carries chi_d(n); the dual series
is on the actual twisted curve with length N_E*d^2/T. -/
theorem actual_prime_twisted_asymmetric_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1) (hgood : ¬ (d : ℤ) ∣ E.discriminant)
    {T : ℝ} (hT : 0 < T) :
    (ellipticCentralValue (E.twist d).curve : ℂ) =
      formalSmoothedPolynomial E.a E.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) T +
        (ellipticFERootNumber E.curve *
          (jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d : ℂ)) *
          actualSmoothedPolynomial (E.twist d) (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 / T) := by
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  have h := actual_asymmetric_AFE hAFE hFE (E.twist d) hΔt hT
  rw [actual_prime_twist_conductor hTw hFE E hE hΔ hd hd24 hgood,
    actual_prime_twist_rootNumber hTw hFE E hE hΔ hd hd24 hgood,
    actualSmoothedPolynomial_prime_twist hTw E hE hΔ hd hd24 hgood (fun _ => 1) T] at h
  simp only [one_mul, Nat.cast_mul, Nat.cast_pow] at h
  rw [formalSmoothedPolynomial_eq_actual E hE hΔ]
  exact h

#print axioms EllipticPrimeQuadraticTwistInput
#print axioms actual_prime_twist_functional_equation
#print axioms actual_prime_twist_conductor
#print axioms actual_prime_twist_rootNumber
#print axioms normalizedActualCoefficient_prime_twist
#print axioms actualSmoothedPolynomial_prime_twist
#print axioms formalCoefficient0_primitive_prime_twist
#print axioms formalSmoothedPolynomial_primitive_prime_twist
#print axioms actual_prime_twisted_asymmetric_AFE

end EllipticFirstMoment
