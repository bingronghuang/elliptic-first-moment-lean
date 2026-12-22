import EllipticFirstMoment.ActualTwistedDeletedAFE
import EllipticFirstMoment.ActualCovarianceSmoothing
import EllipticFirstMoment.FunctionalConductorArithmetic

set_option autoImplicit false

/-!
# The conductor square class in the actual signed dual

The square class is the canonical positive squarefree part of the
actual discriminant/conductor quotient. On negative-discriminant models
the identity chi_d(-N)=chi_d(Delta)*chi_d(R) is derived from its proved
factorization and the raw coprimality condition.

For fixed scale v, deletion index k, and square class r, the remaining
twist coefficient is chi_d(k*r), with the condition (v,d)=1. It is
bounded independently of the model. The actual dual is identified with
this coefficient and the same discriminant character as the covariance
modules. The original root number remains a separate model factor.
No cancellation estimate for it is assumed or asserted.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The root correction uses the actual canonical conductor quotient.
The negative discriminant is essential for the sign on N. -/
theorem actual_conductor_root_correction
    (hcond : EllipticArithmeticConductorInput) (E : ShortModel)
    (hΔneg : E.discriminant < 0) {d : ℕ} (hd : d.Prime)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d =
      jacobiSym E.discriminant d * jacobiSym (conductorSquarefreePart E : ℤ) d := by
  have hs := conductorSquareclass_spec hcond E (ne_of_lt hΔneg)
  have hfactor := hs.2.2.2.2
  have hcop : E.discriminant.natAbs.Coprime d := by
    apply (hd.coprime_iff_not_dvd.mpr ?_).symm
    exact fun h => hgood (Int.natCast_dvd.mpr h)
  have hRdiv : conductorSquarefreePart E ∣ E.discriminant.natAbs := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hsdiv : conductorSquareRootPart E ∣ E.discriminant.natAbs := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have hR2 : jacobiSym (conductorSquarefreePart E : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by simpa only [Int.gcd_natCast_natCast] using
      (hcop.of_dvd_left hRdiv).gcd_eq_one)
  have hs2 : jacobiSym (conductorSquareRootPart E : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by simpa only [Int.gcd_natCast_natCast] using
      (hcop.of_dvd_left hsdiv).gcd_eq_one)
  have hfactorZ : E.discriminant = -(ellipticFEConductor E.curve : ℤ) *
      (conductorSquarefreePart E : ℤ) * (conductorSquareRootPart E : ℤ) ^ 2 := by
    have hcast : (E.discriminant.natAbs : ℤ) = (conductorSquarefreePart E : ℤ) *
        (conductorSquareRootPart E : ℤ) ^ 2 * (ellipticFEConductor E.curve : ℤ) := by
      exact_mod_cast hfactor
    calc
      _ = -(E.discriminant.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg hΔneg, neg_neg]
      _ = _ := by rw [hcast]; ring
  rw [hfactorZ, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, hs2, mul_one]
  calc
    _ = jacobiSym (-(ellipticFEConductor E.curve : ℤ)) d *
        jacobiSym (conductorSquarefreePart E : ℤ) d ^ 2 := by rw [hR2, mul_one]
    _ = _ := by ring

/-- This is a bounded twist coefficient for fixed v,k,r. It does not
depend on the elliptic model or on its original root number. -/
noncomputable def deletedTwistCovarianceWeight (v k r d : ℕ) : ℂ :=
  if v.Coprime d then (jacobiSym ((k * r : ℕ) : ℤ) d : ℂ) else 0

theorem norm_deletedTwistCovarianceWeight_le_one (v k r d : ℕ) :
    ‖deletedTwistCovarianceWeight v k r d‖ ≤ 1 := by
  unfold deletedTwistCovarianceWeight
  split_ifs
  · exact norm_jacobi_intCast_le_one _ _
  · simp only [norm_zero, zero_le_one]

/-- The concrete signed dual is in exactly the discriminant-character
form used in actualCovarianceCoefficient. The root number is retained
outside the finite deletion sum; no periodicity claim is made for it. -/
theorem actualTwistedDeletedDual_eq_covariance_form
    (hcond : EllipticArithmeticConductorInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔneg : E.discriminant < 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hvd : v.Coprime d) (U : ℝ) :
    actualTwistedDeletedDual E d v U =
      ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            (deletedTwistCovarianceWeight v k (conductorSquarefreePart E) d *
              (jacobiSym E.discriminant d : ℂ) *
              actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
                ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)) := by
  unfold actualTwistedDeletedDual
  rw [actual_conductor_root_correction hcond E hΔneg hd hgood, Int.cast_mul]
  simp_rw [actualSmoothedPolynomial_prime_twist hTw E hE (ne_of_lt hΔneg)
    hd hd24 hgood]
  simp only [one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  simp only [deletedTwistCovarianceWeight, if_pos hvd, Nat.cast_mul, jacobiSym.mul_left,
    Int.cast_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- On a fixed square class the bounded twist coefficient is literally
the same function for every model in the class. -/
theorem actualTwistedDeletedDual_eq_fixed_squareclass
    (hcond : EllipticArithmeticConductorInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔneg : E.discriminant < 0)
    {d v r : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hvd : v.Coprime d)
    (hr : conductorSquarefreePart E = r) (U : ℝ) :
    actualTwistedDeletedDual E d v U =
      ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            (deletedTwistCovarianceWeight v k r d * (jacobiSym E.discriminant d : ℂ) *
              actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
                ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)) := by
  simpa only [hr] using actualTwistedDeletedDual_eq_covariance_form
    hcond hTw E hE hΔneg hd hd24 hgood hvd U

#print axioms actual_conductor_root_correction
#print axioms deletedTwistCovarianceWeight
#print axioms norm_deletedTwistCovarianceWeight_le_one
#print axioms actualTwistedDeletedDual_eq_covariance_form
#print axioms actualTwistedDeletedDual_eq_fixed_squareclass

end EllipticFirstMoment
