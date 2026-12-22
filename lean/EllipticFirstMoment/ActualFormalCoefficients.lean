import EllipticFirstMoment.HighPrimeLocalCoefficients
import EllipticFirstMoment.FormalCoefficientBound

set_option autoImplicit false

/-! The complete formal coefficient system equals the actual normalized
elliptic Euler coefficients on primitive nonsingular short equations.
No coefficient-identification hypothesis is assumed. The equality itself
does not use Hasse; only the subsequent divisor bound has that classical
input. Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open WeierstrassCurve ArithmeticFunction IsDedekindDomain NumberField
open Rat.HeightOneSpectrum

theorem actualLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  rw [RationalLocal.LFunction_eq_primeEulerProduct]
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    (primesEquiv v).1 (primesEquiv v).2.isPrimePow
  simp [WeierstrassCurve.localPowerSeries]

noncomputable def normalizedActualCoefficient (W : WeierstrassCurve ℚ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => (W.LFunction n : ℝ) / Real.sqrt n, by simp⟩

theorem normalizedActualCoefficient_apply (W : WeierstrassCurve ℚ) (n : ℕ) :
    normalizedActualCoefficient W n = (W.LFunction n : ℝ) / Real.sqrt n := rfl

theorem normalizedActualCoefficient_isMultiplicative (W : WeierstrassCurve ℚ) :
    (normalizedActualCoefficient W).IsMultiplicative := by
  constructor
  · simp [normalizedActualCoefficient_apply, (actualLFunction_isMultiplicative W).map_one]
  · intro m n hmn
    simp only [normalizedActualCoefficient_apply,
      (actualLFunction_isMultiplicative W).map_mul_of_coprime hmn,
      Int.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), div_mul_div_comm]

theorem sqrt_nat_pow (p n : ℕ) :
    Real.sqrt ((p ^ n : ℕ) : ℝ) = (Real.sqrt p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (p ^ n)), ih, pow_succ]

theorem primitive_smallKappa_one (E : ShortModel) (hE : E.Primitive) :
    SmallPrime.smallKappa E.a E.b = 1 := by
  exact if_pos ⟨hE 2 (by decide), hE 3 (by decide)⟩

/-- Both small primes and every larger prime use the actual rational
finite-place factor. The normalizing denominator is sqrt(p^n). -/
theorem formalCoefficientModel_prime_pow_eq_actual
    (v : HeightOneSpectrum (𝓞 ℚ)) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (n : ℕ) :
    formalCoefficientModel E.a E.b ((primesEquiv v).1 ^ n) =
      normalizedActualCoefficient E.curve ((primesEquiv v).1 ^ n) := by
  letI : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  have he : E.curve.Δ ≠ 0 := by
    rw [ShortModel.curve_discriminant]
    exact_mod_cast hΔ
  have he' : (SmallPrime.padicShortCurve (p := (primesEquiv v).1) E.a E.b).Δ ≠ 0 := by
    rw [← RationalLocal.shortModel_baseChange_padic v E]
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using he
  rw [formalCoefficientModel_apply_prime_pow (primesEquiv v), formalLocalSeries_coeff,
    normalizedActualCoefficient_apply, sqrt_nat_pow]
  by_cases hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3
  · rw [if_pos hp, if_pos (primitive_smallKappa_one E hE),
      RationalLocal.LFunction_apply_prime_pow_eq_padic v E.curve he,
      RationalLocal.shortModel_baseChange_padic,
      SmallPrime.actual_localPowerSeries_eq_extended E.a E.b hp
        (hE _ (primesEquiv v).2) he']
    rfl
  · rw [if_neg hp]
    have hp3 : 3 < (primesEquiv v).1 := by
      have := (primesEquiv v).2.two_le
      omega
    exact (HighPrime.LFunction_short_prime_pow_normalized v hp3 E hE hΔ n).symm

/-- The exact all-index coefficient identification on the original
primitive family. Multiplicativity is used for the unmasked formal
Euler product, whose constant coefficient is one. -/
theorem formalCoefficientModel_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) :
    formalCoefficientModel E.a E.b = normalizedActualCoefficient E.curve := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (formalCoefficientModel E.a E.b) (formalCoefficientModel_isMultiplicative E.a E.b)
    (normalizedActualCoefficient E.curve)
      (normalizedActualCoefficient_isMultiplicative E.curve)).mpr
  intro p n hp
  have h := formalCoefficientModel_prime_pow_eq_actual (primesEquiv.symm ⟨p, hp⟩)
    E hE hΔ n
  have hp' : (primesEquiv (R := 𝓞 ℚ)
      ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)).1 = p :=
    congrArg (fun q : Nat.Primes => q.1)
      ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  rw [hp'] at h
  exact h

theorem formalCoefficient0_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (n : ℕ) :
    formalCoefficient0 E.a E.b n = (E.curve.LFunction n : ℝ) / Real.sqrt n := by
  rw [formalCoefficient0, primitive_smallKappa_one E hE,
    Int.cast_one, one_mul, formalCoefficientModel_eq_actual E hE hΔ]
  rfl

theorem normalizedActualCoefficient_abs_le_divisors (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (n : ℕ) :
    |normalizedActualCoefficient E.curve n| ≤ (n.divisors.card : ℝ) := by
  rw [← formalCoefficientModel_eq_actual E hE hΔ]
  exact formalCoefficientModel_abs_le_divisors hH E.a E.b n

#print axioms actualLFunction_isMultiplicative
#print axioms normalizedActualCoefficient
#print axioms normalizedActualCoefficient_apply
#print axioms normalizedActualCoefficient_isMultiplicative
#print axioms sqrt_nat_pow
#print axioms primitive_smallKappa_one
#print axioms formalCoefficientModel_prime_pow_eq_actual
#print axioms formalCoefficientModel_eq_actual
#print axioms formalCoefficient0_eq_actual
#print axioms normalizedActualCoefficient_abs_le_divisors

end EllipticFirstMoment
