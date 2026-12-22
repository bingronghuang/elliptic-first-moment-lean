import EllipticFirstMoment.SmallPrimeMinimalModelChange
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Integral and minimal models under compatible ring and field isomorphisms

This module transports mathlib's actual `IsIntegral`, `IsMinimal`, and
`reduction`. Compatibility of the two isomorphisms is the commutative
square of the fraction-field inclusions. No normalization of the two
discrete valuations is assumed: their equivalence follows from the two
valuation rings.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.LocalModel

open WeierstrassCurve
open scoped WithZero

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]
  (eR : R ≃+* S) (eK : K ≃+* L)
  (h : ∀ r : R, eK (algebraMap R K r) = algebraMap S L (eR r))

include eR eK h

theorem compatibleEquiv_symm (s : S) :
    eK.symm (algebraMap S L s) = algebraMap R K (eR.symm s) := by
  apply eK.injective
  simpa only [RingEquiv.apply_symm_apply] using (h (eR.symm s)).symm

theorem curve_map_baseChange (W : WeierstrassCurve R) :
    (W.baseChange K).map eK.toRingHom = (W.map eR.toRingHom).baseChange L := by
  ext <;> exact h _

theorem isIntegral_map (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W] :
    WeierstrassCurve.IsIntegral S (W.map eK.toRingHom) := by
  obtain ⟨V, hV⟩ := (inferInstance : WeierstrassCurve.IsIntegral R W).integral
  refine ⟨⟨V.map eR.toRingHom, ?_⟩⟩
  rw [hV]
  exact curve_map_baseChange eR eK h V

theorem isIntegral_map_iff (W : WeierstrassCurve K) :
    WeierstrassCurve.IsIntegral S (W.map eK.toRingHom) ↔
      WeierstrassCurve.IsIntegral R W := by
  constructor
  · intro hW
    letI := hW
    have h' := isIntegral_map eR.symm eK.symm
      (compatibleEquiv_symm eR eK h) (W.map eK.toRingHom)
    simpa only [WeierstrassCurve.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp,
      WeierstrassCurve.map_id] using h'
  · intro hW
    letI := hW
    exact isIntegral_map eR eK h W

theorem integralModel_map (W : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral R W]
    [WeierstrassCurve.IsIntegral S (W.map eK.toRingHom)] :
    integralModel S (W.map eK.toRingHom) =
      (integralModel R W).map eR.toRingHom := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective S L)
  change (integralModel S (W.map eK.toRingHom)).baseChange L =
    ((integralModel R W).map eR.toRingHom).baseChange L
  rw [← curve_map_baseChange eR eK h,
    baseChange_integralModel_eq, baseChange_integralModel_eq]

theorem valuation_le_one_map_iff (x : K) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 ↔
      (IsDiscreteValuationRing.maximalIdeal S).valuation L (eK x) ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    rw [h]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  · intro hx
    obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    have hx' : x = algebraMap R K (eR.symm s) := by
      apply eK.injective
      rw [h, RingEquiv.apply_symm_apply, hs]
    rw [hx']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

theorem valuation_isEquiv :
    ((IsDiscreteValuationRing.maximalIdeal R).valuation K).IsEquiv
      (((IsDiscreteValuationRing.maximalIdeal S).valuation L).comap eK.toRingHom) := by
  apply Valuation.isEquiv_iff_val_le_one.mpr
  intro x
  exact valuation_le_one_map_iff eR eK h x

theorem isMinimal_map (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W] :
    WeierstrassCurve.IsMinimal S (W.map eK.toRingHom) := by
  letI := isIntegral_map eR eK h W
  constructor
  rw [maximalFor_iff_forall_gt]
  refine ⟨by simpa only [one_smul] using
    (inferInstance : WeierstrassCurve.IsIntegral S (W.map eK.toRingHom)), ?_⟩
  intro C hlt hC
  letI := hC
  let D : VariableChange K := C.map eK.symm.toRingHom
  have hD : (D • W).map eK.toRingHom = C • (W.map eK.toRingHom) := by
    rw [← map_variableChange]
    simp only [D, VariableChange.map_map, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, VariableChange.map_id]
  letI : WeierstrassCurve.IsIntegral R (D • W) :=
    (isIntegral_map_iff eR eK h (D • W)).mp (by rw [hD]; exact hC)
  have hle := EllipticFirstMoment.SmallPrime.minimal_discriminant_valuation_ge (R := R) W D
  have hle' := (valuation_isEquiv eR eK h (D • W).Δ W.Δ).mp hle
  change (IsDiscreteValuationRing.maximalIdeal S).valuation L
      (eK.toRingHom (D • W).Δ) ≤
    (IsDiscreteValuationRing.maximalIdeal S).valuation L (eK.toRingHom W.Δ) at hle'
  rw [← map_Δ, ← map_Δ, hD] at hle'
  change (valuation_Δ_aux S ((1 : VariableChange L) • W.map eK.toRingHom) : ℤᵐ⁰) <
    (valuation_Δ_aux S (C • W.map eK.toRingHom) : ℤᵐ⁰) at hlt
  simp only [one_smul, valuation_Δ_aux_eq_of_isIntegral] at hlt
  exact (not_lt_of_ge hle') hlt

theorem isMinimal_map_iff (W : WeierstrassCurve K) :
    WeierstrassCurve.IsMinimal S (W.map eK.toRingHom) ↔
      WeierstrassCurve.IsMinimal R W := by
  constructor
  · intro hW
    letI := hW
    have h' := isMinimal_map eR.symm eK.symm
      (compatibleEquiv_symm eR eK h) (W.map eK.toRingHom)
    simpa only [WeierstrassCurve.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp,
      WeierstrassCurve.map_id] using h'
  · intro hW
    letI := hW
    exact isMinimal_map eR eK h W

theorem reduction_map (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal S (W.map eK.toRingHom)] :
    (W.map eK.toRingHom).reduction S =
      (W.reduction R).map (IsLocalRing.ResidueField.mapEquiv eR).toRingHom := by
  rw [reduction, reduction, integralModel_map eR eK h]
  ext <;> rfl

theorem hasGoodReduction_map_iff (W : WeierstrassCurve K) :
    (W.map eK.toRingHom).HasGoodReduction S ↔ W.HasGoodReduction R := by
  rw [hasGoodReduction_iff, hasGoodReduction_iff, isMinimal_map_iff eR eK h, map_Δ]
  exact and_congr_right (fun _ => (valuation_isEquiv eR eK h).eq_one_iff_eq_one.symm)

theorem hasMultiplicativeReduction_map_iff (W : WeierstrassCurve K) :
    (W.map eK.toRingHom).HasMultiplicativeReduction S ↔
      W.HasMultiplicativeReduction R := by
  rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff,
    isMinimal_map_iff eR eK h, map_Δ, map_c₄]
  exact and_congr_right (fun _ => and_congr
    (valuation_isEquiv eR eK h).lt_one_iff_lt_one.symm
    (valuation_isEquiv eR eK h).eq_one_iff_eq_one.symm)

theorem hasAdditiveReduction_map_iff (W : WeierstrassCurve K) :
    (W.map eK.toRingHom).HasAdditiveReduction S ↔ W.HasAdditiveReduction R := by
  rw [hasAdditiveReduction_iff, hasAdditiveReduction_iff,
    isMinimal_map_iff eR eK h, map_Δ, map_c₄]
  exact and_congr_right (fun _ => and_congr
    (valuation_isEquiv eR eK h).lt_one_iff_lt_one.symm
    (valuation_isEquiv eR eK h).lt_one_iff_lt_one.symm)

#print axioms compatibleEquiv_symm
#print axioms curve_map_baseChange
#print axioms isIntegral_map
#print axioms isIntegral_map_iff
#print axioms integralModel_map
#print axioms valuation_le_one_map_iff
#print axioms valuation_isEquiv
#print axioms isMinimal_map
#print axioms isMinimal_map_iff
#print axioms reduction_map
#print axioms hasGoodReduction_map_iff
#print axioms hasMultiplicativeReduction_map_iff
#print axioms hasAdditiveReduction_map_iff

end EllipticFirstMoment.LocalModel
