import EllipticFirstMoment.HighPrimeLocalPolynomial
import EllipticFirstMoment.RationalCompletionFactors
import EllipticFirstMoment.SmallPrimeCoefficientBound
import EllipticFirstMoment.DeletionLocal

set_option autoImplicit false

/-! The actual prime-power coefficients agree with the formal cubic
recurrence at p > 3 on primitive nonsingular short models. Both the local
model comparison and analytic normalization are conclusions. This file
is a development draft awaiting compilation. -/

namespace EllipticFirstMoment.HighPrime

open WeierstrassCurve SmallPrime NumberField

theorem localPowerSeries_short_coeff (a b : ℤ) {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0) (n : ℕ) :
    ((padicShortCurve (p := p) a b).localPowerSeries ℤ_[p]).coeff n =
      cubicLocalCoeff (a : ZMod p) (b : ZMod p) n := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨h2, h3⟩ := prime_residue_two_three_ne_zero hp
  have h16 : (-16 : ZMod p) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 4 h2) using 1 <;> ring
  have hg : (if (coefficientCurve ![0, 0, 0, (a : ZMod p), (b : ZMod p)]).Δ ≠ 0
      then (p : ℤ) else 0) =
        (p : ℤ) * cubicGood (a : ZMod p) (b : ZMod p) := by
    simp only [shortResidue_discriminant, ne_eq, mul_eq_zero, h16, false_or,
      cubicGood]
    by_cases hd : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 = 0 <;>
      simp only [hd, not_true_eq_false, not_false_eq_true, if_false, if_true,
        mul_zero, mul_one]
  rw [WeierstrassCurve.localPowerSeries, localPolynomial_short_eq_finite a b hp hprim hΔ,
    finiteReductionPolynomial_inv_coeff, finiteTrace_short_eq_cubicTrace hF, hg]
  simp only [cubicLocalCoeff, ZMod.card]

theorem localPowerSeries_short_coeff_normalized (a b : ℤ) {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0) (n : ℕ) :
    ((((padicShortCurve (p := p) a b).localPowerSeries ℤ_[p]).coeff n : ℤ) : ℝ) /
        (Real.sqrt p) ^ n = primeCubicCoeff p a b n := by
  rw [localPowerSeries_short_coeff a b hp hprim hΔ, primeCubicCoeff_eq_normalized]

/-- Prime-power extraction is for mathlib's global arithmetic L-function
over the actual rational finite-place index. -/
theorem LFunction_short_prime_pow_normalized
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hp : 3 < (Rat.HeightOneSpectrum.primesEquiv v).1)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (n : ℕ) :
    letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    (E.curve.LFunction ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ n) : ℝ) /
        (Real.sqrt (Rat.HeightOneSpectrum.primesEquiv v).1) ^ n =
      primeCubicCoeff (Rat.HeightOneSpectrum.primesEquiv v).1 E.a E.b n := by
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  change (E.curve.LFunction ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ n) : ℝ) /
      (Real.sqrt (Rat.HeightOneSpectrum.primesEquiv v).1) ^ n =
    primeCubicCoeff (Rat.HeightOneSpectrum.primesEquiv v).1 E.a E.b n
  have he : E.curve.Δ ≠ 0 := by
    rw [ShortModel.curve_discriminant]
    exact_mod_cast hΔ
  have he' : (E.curve.baseChange ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]).Δ ≠ 0 := by
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using he
  rw [RationalLocal.LFunction_apply_prime_pow_eq_padic v E.curve he,
    RationalLocal.shortModel_baseChange_padic]
  apply localPowerSeries_short_coeff_normalized E.a E.b hp
    (hE _ (Rat.HeightOneSpectrum.primesEquiv v).2)
  rw [← RationalLocal.shortModel_baseChange_padic v E]
  exact he'

#print axioms localPowerSeries_short_coeff
#print axioms localPowerSeries_short_coeff_normalized
#print axioms LFunction_short_prime_pow_normalized

end EllipticFirstMoment.HighPrime
