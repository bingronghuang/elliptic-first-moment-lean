import EllipticFirstMoment.EulerProductPrimePowers
import EllipticFirstMoment.RationalCompletionSmallPrimes

/-!
# Prime-power coefficients of mathlib's rational elliptic L-function

The finite-place index is retained throughout. Its residue cardinal is
the corresponding rational prime, so the general finite-product
extraction theorem applies to the actual global arithmetic function.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.RationalLocal

open WeierstrassCurve IsDedekindDomain NumberField ArithmeticFunction
open Rat.HeightOneSpectrum EllipticFirstMoment.SmallPrime

theorem prime_generator_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => (primesEquiv v).1) := by
  intro v w hvw
  apply primesEquiv.injective
  exact Subtype.ext hvw

theorem LFunction_eq_primeEulerProduct (W : WeierstrassCurve ℚ) :
    W.LFunction = eulerProduct (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ofPowerSeries (primesEquiv v).1
        ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))) := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor
  rw [completion_residue_card]

theorem LFunction_apply_prime_pow (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction ((primesEquiv v).1 ^ k) =
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)).coeff k := by
  rw [LFunction_eq_primeEulerProduct]
  apply EllipticFirstMoment.EulerProduct.eulerProduct_apply_prime_pow
    (fun w : HeightOneSpectrum (𝓞 ℚ) => (primesEquiv w).1)
    (fun w => (primesEquiv w).2) prime_generator_injective
  intro w
  simp [WeierstrassCurve.localPowerSeries]

theorem LFunction_apply_small_prime_pow (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3)
    (hΔ : W.Δ ≠ 0) (k : ℕ) :
    letI : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
    W.LFunction ((primesEquiv v).1 ^ k) =
      ((W.baseChange ℚ_[(primesEquiv v).1]).localPowerSeries ℤ_[(primesEquiv v).1]).coeff k := by
  letI : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  exact (LFunction_apply_prime_pow W v k).trans
    (congrArg (fun f => f.coeff k) (completion_localPowerSeries_eq_padic v W hp hΔ))

theorem LFunction_small_prime_pow_congr (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3)
    (E E' : ShortModel)
    (ha : E.a ≡ E'.a [ZMOD ((primesEquiv v).1 : ℤ) ^ 7])
    (hb : E.b ≡ E'.b [ZMOD ((primesEquiv v).1 : ℤ) ^ 7])
    (hprim : PrimitiveAt (primesEquiv v).1 E.a E.b)
    (hΔ : E.discriminant ≠ 0) (hΔ' : E'.discriminant ≠ 0) (k : ℕ) :
    E.curve.LFunction ((primesEquiv v).1 ^ k) =
      E'.curve.LFunction ((primesEquiv v).1 ^ k) := by
  rw [LFunction_apply_prime_pow, LFunction_apply_prime_pow]
  unfold WeierstrassCurve.localPowerSeries
  rw [completion_shortModel_localPolynomial_congr v hp E E' ha hb hprim hΔ hΔ']

#print axioms prime_generator_injective
#print axioms LFunction_eq_primeEulerProduct
#print axioms LFunction_apply_prime_pow
#print axioms LFunction_apply_small_prime_pow
#print axioms LFunction_small_prime_pow_congr

end EllipticFirstMoment.RationalLocal
