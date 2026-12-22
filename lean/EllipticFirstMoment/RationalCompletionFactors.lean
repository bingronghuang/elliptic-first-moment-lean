import EllipticFirstMoment.MinimalLocalPolynomialChange
import EllipticFirstMoment.RationalPrimePowerCoefficients

set_option autoImplicit false

/-! All rational finite-place factors are the corresponding p-adic
factors. This uses the proved model independence of the actual local
polynomial. No restriction to p=2 or 3 occurs. Draft awaiting build. -/

namespace EllipticFirstMoment.RationalLocal

open WeierstrassCurve IsDedekindDomain NumberField
open Rat.HeightOneSpectrum EllipticFirstMoment.LocalModel

variable (v : HeightOneSpectrum (𝓞 ℚ))

local instance : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩

theorem completion_localPolynomial_eq_padic_all (W : WeierstrassCurve ℚ)
    (hΔ : W.Δ ≠ 0) :
    (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      (W.baseChange ℚ_[(primesEquiv v).1]).localPolynomial ℤ_[(primesEquiv v).1] := by
  have hc : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using hΔ
  simpa only [completion_baseChange_padic] using
    localPolynomial_map_ringEquiv
      (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
      (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
      (completion_compatible v) (W.baseChange (v.adicCompletion ℚ)) hc

theorem completion_localPowerSeries_eq_padic_all (W : WeierstrassCurve ℚ)
    (hΔ : W.Δ ≠ 0) :
    (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) =
      (W.baseChange ℚ_[(primesEquiv v).1]).localPowerSeries ℤ_[(primesEquiv v).1] := by
  unfold WeierstrassCurve.localPowerSeries
  rw [completion_localPolynomial_eq_padic_all v W hΔ]

theorem LFunction_apply_prime_pow_eq_padic (W : WeierstrassCurve ℚ)
    (hΔ : W.Δ ≠ 0) (k : ℕ) :
    W.LFunction ((primesEquiv v).1 ^ k) =
      ((W.baseChange ℚ_[(primesEquiv v).1]).localPowerSeries
        ℤ_[(primesEquiv v).1]).coeff k := by
  rw [LFunction_apply_prime_pow, completion_localPowerSeries_eq_padic_all v W hΔ]

#print axioms completion_localPolynomial_eq_padic_all
#print axioms completion_localPowerSeries_eq_padic_all
#print axioms LFunction_apply_prime_pow_eq_padic

end EllipticFirstMoment.RationalLocal
