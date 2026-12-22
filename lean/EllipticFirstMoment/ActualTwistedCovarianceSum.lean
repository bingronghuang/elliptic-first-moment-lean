import EllipticFirstMoment.ActualTwistedRootCorrection

set_option autoImplicit false

/-!
# The actual good-twist sum on a fixed conductor square class

The restriction d not dividing the discriminant is removed by the zero
value of the Jacobi symbol. The restriction (v,d)=1 is already part of
the bounded fixed v,k,r twist coefficient. Hence the twist set on the
covariance side is one common finite set for all models in the class.
The actual reciprocal Euler coefficient and original root number remain
outside that twist sum. No signed-dual estimate is an input.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem jacobi_discriminant_zero_of_prime_dvd (E : ShortModel)
    {d : ℕ} (hd : d.Prime) (hbad : (d : ℤ) ∣ E.discriminant) :
    jacobiSym E.discriminant d = 0 := by
  apply jacobiSym.eq_zero_iff.mpr
  refine ⟨hd.ne_zero, ?_⟩
  intro hgcd
  have hcop : E.discriminant.natAbs.Coprime d := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hgcd
  exact (hd.coprime_iff_not_dvd.mp hcop.symm) (Int.natCast_dvd.mp hbad)

/-- The good-twist filter disappears on the covariance side without
enlarging a signed sum. Bad twists contribute exactly zero there. -/
theorem actual_good_twist_dual_sum_eq_covariance
    (hcond : EllipticArithmeticConductorInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔneg : E.discriminant < 0)
    (D : Finset ℕ) (hD : ∀ d ∈ D, d.Prime) (hD24 : ∀ d ∈ D, d % 24 = 1)
    (v r : ℕ) (hr : conductorSquarefreePart E = r) (U : ℝ) :
    (∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
      actualTwistedDeletedDual E d v U) =
      ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            ∑ d ∈ D, deletedTwistCovarianceWeight v k r d *
              (jacobiSym E.discriminant d : ℂ) *
              actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
                ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U) := by
  have hterm (d : ℕ) (hdD : d ∈ D) :
      (if v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant then
        actualTwistedDeletedDual E d v U else 0) =
      ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            (deletedTwistCovarianceWeight v k r d *
              (jacobiSym E.discriminant d : ℂ) *
              actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
                ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)) := by
    by_cases hvd : v.Coprime d
    · by_cases hgood : ¬ (d : ℤ) ∣ E.discriminant
      · rw [if_pos ⟨hvd, hgood⟩]
        exact actualTwistedDeletedDual_eq_fixed_squareclass hcond hTw E hE hΔneg
          (hD d hdD) (hD24 d hdD) hgood hvd hr U
      · have hzero := jacobi_discriminant_zero_of_prime_dvd E (hD d hdD)
          (not_not.mp hgood)
        simp only [hgood, and_false, if_false, hzero, Int.cast_zero, mul_zero,
          zero_mul, Finset.sum_const_zero]
    · simp only [hvd, false_and, if_false, deletedTwistCovarianceWeight,
        zero_mul, mul_zero, Finset.sum_const_zero]
  calc
    _ = ∑ d ∈ D, ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            (deletedTwistCovarianceWeight v k r d *
              (jacobiSym E.discriminant d : ℂ) *
              actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
                ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl hterm
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The raw discriminant condition has exactly the two local parts
used in the preceding sum identity. -/
theorem prime_good_scaled_model_iff (E : ShortModel) (v : ℕ)
    {d : ℕ} (hd : d.Prime) :
    (¬ (d : ℤ) ∣ (E.scale v).discriminant) ↔
      v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant := by
  have hdZ : Prime (d : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hd)
  rw [ShortModel.discriminant_scale]
  constructor
  · intro h
    refine ⟨(hd.coprime_iff_not_dvd.mpr ?_).symm, ?_⟩
    · intro hdv
      have hdvZ : (d : ℤ) ∣ (v : ℤ) := by exact_mod_cast hdv
      exact h ((dvd_pow hdvZ (by decide : 12 ≠ 0)).mul_right _)
    · exact fun hE => h (hE.mul_left _)
  · rintro ⟨hvd, hgood⟩ h
    rcases hdZ.dvd_mul.mp h with hv | hE
    · have hdv : d ∣ v := by exact_mod_cast hdZ.dvd_of_dvd_pow hv
      exact (hd.coprime_iff_not_dvd.mp hvd.symm) hdv
    · exact hgood hE

#print axioms jacobi_discriminant_zero_of_prime_dvd
#print axioms actual_good_twist_dual_sum_eq_covariance
#print axioms prime_good_scaled_model_iff

end EllipticFirstMoment
