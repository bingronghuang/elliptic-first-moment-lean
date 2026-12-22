import EllipticFirstMoment.SmallPrimeLocalEquivalence
import EllipticFirstMoment.Family
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# The actual rational completion factors at two and three

These are the local factors that occur in `WeierstrassCurve.LFunction`.
The completion is identified with the p-adic field using mathlib's
canonical isomorphism; its integer-ring compatibility is proved in
`Mathlib.NumberTheory.Padics.HeightOneSpectrum`.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.RationalLocal

open WeierstrassCurve IsDedekindDomain NumberField
open Rat.HeightOneSpectrum EllipticFirstMoment.SmallPrime

variable (v : HeightOneSpectrum (𝓞 ℚ))

local instance : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩

noncomputable def completionResidueEquiv :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (primesEquiv v).1 :=
  (IsLocalRing.ResidueField.mapEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField

theorem completion_residue_card :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v).1 := by
  rw [Nat.card_congr (completionResidueEquiv v).toEquiv]
  simp [Nat.card_eq_fintype_card]

theorem completion_compatible (x : v.adicCompletionIntegers ℚ) :
    (adicCompletion.padicEquiv v)
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) x) =
      algebraMap ℤ_[(primesEquiv v).1] ℚ_[(primesEquiv v).1]
        (adicCompletionIntegers.padicIntEquiv v x) := by
  exact (adicCompletionIntegers.coe_padicIntEquiv_apply v x).symm

theorem completion_baseChange_padic (W : WeierstrassCurve ℚ) :
    (W.baseChange (v.adicCompletion ℚ)).map
        (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv.toRingHom =
      W.baseChange ℚ_[(primesEquiv v).1] := by
  exact W.map_baseChange (adicCompletion.padicEquiv v).toAlgEquiv.toAlgHom

theorem completion_localPolynomial_eq_padic (W : WeierstrassCurve ℚ)
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3) (hΔ : W.Δ ≠ 0) :
    (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      (W.baseChange ℚ_[(primesEquiv v).1]).localPolynomial ℤ_[(primesEquiv v).1] := by
  have hc : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using hΔ
  simpa only [completion_baseChange_padic] using
    localPolynomial_map_padic
      (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
      (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
      (completion_compatible v) (W.baseChange (v.adicCompletion ℚ)) hp hc

theorem completion_localPowerSeries_eq_padic (W : WeierstrassCurve ℚ)
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3) (hΔ : W.Δ ≠ 0) :
    (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) =
      (W.baseChange ℚ_[(primesEquiv v).1]).localPowerSeries ℤ_[(primesEquiv v).1] := by
  unfold WeierstrassCurve.localPowerSeries
  rw [completion_localPolynomial_eq_padic v W hp hΔ]

theorem completion_localEulerFactor_eq_padic (W : WeierstrassCurve ℚ)
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3) (hΔ : W.Δ ≠ 0) :
    (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
      (W.baseChange ℚ_[(primesEquiv v).1]).localEulerFactor ℤ_[(primesEquiv v).1] := by
  unfold WeierstrassCurve.localEulerFactor
  rw [completion_localPowerSeries_eq_padic v W hp hΔ,
    completion_residue_card, padic_residueField_card]

theorem shortModel_baseChange_padic (E : ShortModel) :
    E.curve.baseChange ℚ_[(primesEquiv v).1] =
      padicShortCurve (p := (primesEquiv v).1) E.a E.b := by
  ext <;> simp [ShortModel.curve, WeierstrassCurve.baseChange, padicShortCurve]

theorem completion_shortModel_localPolynomial_congr
    (hp : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = 3)
    (E E' : ShortModel)
    (ha : E.a ≡ E'.a [ZMOD ((primesEquiv v).1 : ℤ) ^ 7])
    (hb : E.b ≡ E'.b [ZMOD ((primesEquiv v).1 : ℤ) ^ 7])
    (hprim : PrimitiveAt (primesEquiv v).1 E.a E.b)
    (hΔ : E.discriminant ≠ 0) (hΔ' : E'.discriminant ≠ 0) :
    (E.curve.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      (E'.curve.baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) := by
  have he : E.curve.Δ ≠ 0 := by rw [ShortModel.curve_discriminant]; exact_mod_cast hΔ
  have he' : E'.curve.Δ ≠ 0 := by rw [ShortModel.curve_discriminant]; exact_mod_cast hΔ'
  rw [completion_localPolynomial_eq_padic v E.curve hp he,
    completion_localPolynomial_eq_padic v E'.curve hp he',
    shortModel_baseChange_padic, shortModel_baseChange_padic]
  apply actual_localPolynomial_congr hp ha hb hprim
  · rw [← shortModel_baseChange_padic v E]
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using he
  · rw [← shortModel_baseChange_padic v E']
    simpa only [WeierstrassCurve.baseChange, map_Δ, map_ne_zero] using he'

#print axioms completion_residue_card
#print axioms completion_compatible
#print axioms completion_baseChange_padic
#print axioms completion_localPolynomial_eq_padic
#print axioms completion_localPowerSeries_eq_padic
#print axioms completion_localEulerFactor_eq_padic
#print axioms shortModel_baseChange_padic
#print axioms completion_shortModel_localPolynomial_congr

end EllipticFirstMoment.RationalLocal
