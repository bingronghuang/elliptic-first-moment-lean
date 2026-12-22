import EllipticFirstMoment.LocalReductionEquivalence
import EllipticFirstMoment.SmallPrimeLocalPeriodicity

/-!
# Local Euler data transported to the p-adic field at two and three

The chosen minimal model over the source DVR is mapped to an actual
minimal p-adic model. Its local polynomial is then identified using the
proved finite residue calculation and minimal-model comparison.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve Polynomial
open EllipticFirstMoment.LocalModel

variable {p : ℕ} [Fact p.Prime]

theorem minimalLocalPolynomial_eq_finite_data (M : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] M] (hp : p = 2 ∨ p = 3) :
    minimalLocalPolynomial ℤ_[p] M = finiteReductionPolynomial p
      (weierstrassCoefficient ((M.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) := by
  classical
  let c := weierstrassCoefficient ((M.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)
  change minimalLocalPolynomial ℤ_[p] M = finiteReductionPolynomial p c
  unfold minimalLocalPolynomial
  rw [padic_residueField_card]
  by_cases hg : M.HasGoodReduction ℤ_[p]
  · have hd : (coefficientCurve c).Δ ≠ 0 := (padic_goodReduction_iff_finite M).mp hg
    rw [if_pos hg, padic_goodReduction_trace M hg, finiteReductionPolynomial, if_pos hd]
  · have hd : (coefficientCurve c).Δ = 0 := by
      by_contra hn
      exact hg ((padic_goodReduction_iff_finite M).mpr hn)
    rw [if_neg hg]
    by_cases hm : M.HasMultiplicativeReduction ℤ_[p]
    · have hc : (coefficientCurve c).c₄ ≠ 0 :=
        ((padic_multiplicativeReduction_iff_finite M).mp hm).2
      have ht := nodal_trace_small hp c hd hc
      by_cases hs : M.HasSplitMultiplicativeReduction ℤ_[p]
      · have hn : (nodePolynomial c).Splits := ((padic_splitReduction_iff M).mp hs).2
        rw [if_pos hn] at ht
        simp [hs, finiteReductionPolynomial, hd, ht]
      · have hn : ¬ (nodePolynomial c).Splits := fun hn =>
          hs ((padic_splitReduction_iff M).mpr ⟨hm, hn⟩)
        rw [if_neg hn] at ht
        simp [hs, hm, finiteReductionPolynomial, hd, ht]
    · have hc : (coefficientCurve c).c₄ = 0 := by
        by_contra hn
        exact hm ((padic_multiplicativeReduction_iff_finite M).mpr ⟨hd, hn⟩)
      have hs : ¬ M.HasSplitMultiplicativeReduction ℤ_[p] :=
        fun hs => hm hs.toHasMultiplicativeReduction
      have ht := additive_trace_small hp c hd hc
      simp [hs, hm, finiteReductionPolynomial, hd, ht]

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (eR : R ≃+* ℤ_[p]) (eK : K ≃+* ℚ_[p])
  (h : ∀ r : R, eK (algebraMap R K r) = algebraMap ℤ_[p] ℚ_[p] (eR r))

include eR eK h

theorem localPolynomial_map_padic (W : WeierstrassCurve K)
    (hp : p = 2 ∨ p = 3) (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R = (W.map eK.toRingHom).localPolynomial ℤ_[p] := by
  let D := ((W.exists_isMinimal R).choose).map eK.toRingHom
  have hD : D • W.map eK.toRingHom = (W.minimal R).map eK.toRingHom := by
    exact map_variableChange W (W.exists_isMinimal R).choose eK.toRingHom
  letI := isMinimal_map eR eK h (W.minimal R)
  letI : WeierstrassCurve.IsMinimal ℤ_[p] (D • W.map eK.toRingHom) := by
    rw [hD]
    infer_instance
  have hΔ' : (W.map eK.toRingHom).Δ ≠ 0 := by
    simpa only [map_Δ, _root_.map_ne_zero] using hΔ
  rw [localPolynomial_eq_minimalLocalPolynomial,
    ← minimalLocalPolynomial_map eR eK h (W.minimal R),
    minimalLocalPolynomial_eq_finite_data _ hp,
    localPolynomial_eq_any_minimal_finite_data _ D hp hΔ',
    padic_reduction_congr hD]

theorem localPowerSeries_map_padic (W : WeierstrassCurve K)
    (hp : p = 2 ∨ p = 3) (hΔ : W.Δ ≠ 0) :
    W.localPowerSeries R = (W.map eK.toRingHom).localPowerSeries ℤ_[p] := by
  unfold WeierstrassCurve.localPowerSeries
  rw [localPolynomial_map_padic eR eK h W hp hΔ]

theorem localEulerFactor_map_padic (W : WeierstrassCurve K)
    (hp : p = 2 ∨ p = 3) (hΔ : W.Δ ≠ 0) :
    W.localEulerFactor R = (W.map eK.toRingHom).localEulerFactor ℤ_[p] := by
  unfold WeierstrassCurve.localEulerFactor
  rw [localPowerSeries_map_padic eR eK h W hp hΔ,
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eR).toEquiv]

#print axioms minimalLocalPolynomial_eq_finite_data
#print axioms localPolynomial_map_padic
#print axioms localPowerSeries_map_padic
#print axioms localEulerFactor_map_padic

end EllipticFirstMoment.SmallPrime
