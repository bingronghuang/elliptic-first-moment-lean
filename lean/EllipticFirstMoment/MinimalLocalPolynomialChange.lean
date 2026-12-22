import EllipticFirstMoment.LocalReductionEquivalence
import EllipticFirstMoment.NodePolynomialChange

set_option autoImplicit false

/-! Model independence of mathlib's actual local Euler polynomial.
The reduction point count and splitting predicate are transported through
the integral change between minimal models. No local polynomial identity
is imposed as an input. Development draft awaiting build. -/

namespace EllipticFirstMoment.LocalModel

open WeierstrassCurve SmallPrime

theorem point_card_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (D : VariableChange F)
    [(D • W).IsElliptic] :
    Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((equationSolutionsEquiv W D).optionCongr.trans W.toAffine.pointEquiv.symm))

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Equality transports the minimality proof together with the curve,
so subsequent rewrites act on the reduction rather than its dependent argument. -/
theorem minimal_reduction_congr {U V : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R U] [WeierstrassCurve.IsMinimal R V]
    (h : U = V) : U.reduction R = V.reduction R := by
  subst V
  rfl

theorem minimalLocalPolynomial_congr {U V : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R U] [WeierstrassCurve.IsMinimal R V]
    (h : U = V) : minimalLocalPolynomial R U = minimalLocalPolynomial R V := by
  subst V
  rfl

theorem goodReduction_minimal_change_iff (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    (C • W).HasGoodReduction R ↔ W.HasGoodReduction R := by
  obtain ⟨D, hD⟩ := minimal_change_descends (R := R) W C hΔ
  rw [goodReduction_iff_reduction_discriminant,
    goodReduction_iff_reduction_discriminant, reduction_change_of_descent W C D hD]
  exact not_congr (discriminant_zero_change_iff _ _)

theorem multiplicativeReduction_minimal_change_iff (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    (C • W).HasMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R := by
  obtain ⟨D, hD⟩ := minimal_change_descends (R := R) W C hΔ
  rw [multiplicativeReduction_iff_reduction_invariants,
    multiplicativeReduction_iff_reduction_invariants, reduction_change_of_descent W C D hD]
  simp only [discriminant_zero_change_iff, variableChange_c₄, ne_eq, mul_eq_zero,
    pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0), Units.ne_zero, false_or]

theorem splitReduction_minimal_change_iff (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    (C • W).HasSplitMultiplicativeReduction R ↔ W.HasSplitMultiplicativeReduction R := by
  obtain ⟨D, hD⟩ := minimal_change_descends (R := R) W C hΔ
  rw [splitReduction_iff_node, splitReduction_iff_node,
    multiplicativeReduction_minimal_change_iff W C hΔ]
  by_cases hm : W.HasMultiplicativeReduction R
  · have hc : (W.reduction R).c₄ ≠ 0 :=
      ((multiplicativeReduction_iff_reduction_invariants W).mp hm).2
    rw [reduction_change_of_descent W C D hD,
      nodePolynomial_splits_variableChange_iff _ _ hc]
  · simp only [hm, false_and]

theorem residue_point_card_minimal_change (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0)
    (hg : W.HasGoodReduction R) :
    Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨D, hD⟩ := minimal_change_descends (R := R) W C hΔ
  letI : (W.reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hg
  rw [reduction_change_of_descent W C D hD]
  exact point_card_variableChange _ _

theorem minimalLocalPolynomial_change (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    minimalLocalPolynomial R (C • W) = minimalLocalPolynomial R W := by
  classical
  unfold minimalLocalPolynomial
  rw [goodReduction_minimal_change_iff W C hΔ,
    splitReduction_minimal_change_iff W C hΔ,
    multiplicativeReduction_minimal_change_iff W C hΔ]
  by_cases hg : W.HasGoodReduction R
  · rw [if_pos hg, if_pos hg, residue_point_card_minimal_change W C hΔ hg]
  · rw [if_neg hg, if_neg hg]

/-- The arbitrary chosen minimal model in `localPolynomial` may be
replaced by any specified minimal model related by a genuine change. -/
theorem localPolynomial_eq_any_minimal (W : WeierstrassCurve K)
    (D : VariableChange K) [WeierstrassCurve.IsMinimal R (D • W)]
    (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R = minimalLocalPolynomial R (D • W) := by
  let M := (W.exists_isMinimal R).choose
  have hM : (M * D⁻¹) • (D • W) = W.minimal R := by
    rw [mul_smul, inv_smul_smul]
    rfl
  letI : WeierstrassCurve.IsMinimal R ((M * D⁻¹) • (D • W)) := by
    rw [hM]
    infer_instance
  have hd : (D • W).Δ ≠ 0 := (not_congr (discriminant_zero_change_iff W D)).mpr hΔ
  rw [localPolynomial_eq_minimalLocalPolynomial, ← minimalLocalPolynomial_congr (R := R) hM]
  exact minimalLocalPolynomial_change (D • W) (M * D⁻¹) hd

theorem localPolynomial_eq_of_minimal (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R = minimalLocalPolynomial R W := by
  letI : WeierstrassCurve.IsMinimal R ((1 : VariableChange K) • W) := by
    simpa only [one_smul] using
      (inferInstance : WeierstrassCurve.IsMinimal R W)
  simpa only [one_smul] using localPolynomial_eq_any_minimal
    (R := R) W (1 : VariableChange K) hΔ

variable {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- Transport of the actual local polynomial across a compatible
isomorphism of valued fields, without a small-prime restriction. -/
theorem localPolynomial_map_ringEquiv (eR : R ≃+* S) (eK : K ≃+* L)
    (h : ∀ r : R, eK (algebraMap R K r) = algebraMap S L (eR r))
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R = (W.map eK.toRingHom).localPolynomial S := by
  let D := ((W.exists_isMinimal R).choose).map eK.toRingHom
  have hD : D • W.map eK.toRingHom = (W.minimal R).map eK.toRingHom := by
    exact map_variableChange W (W.exists_isMinimal R).choose eK.toRingHom
  letI := isMinimal_map eR eK h (W.minimal R)
  letI : WeierstrassCurve.IsMinimal S (D • W.map eK.toRingHom) := by
    rw [hD]
    infer_instance
  have hΔ' : (W.map eK.toRingHom).Δ ≠ 0 := by
    simpa only [map_Δ, map_ne_zero] using hΔ
  rw [localPolynomial_eq_minimalLocalPolynomial,
    ← minimalLocalPolynomial_map eR eK h (W.minimal R),
    localPolynomial_eq_any_minimal (R := S) (W.map eK.toRingHom) D hΔ',
    minimalLocalPolynomial_congr (R := S) hD]

#print axioms point_card_variableChange
#print axioms minimal_reduction_congr
#print axioms minimalLocalPolynomial_congr
#print axioms goodReduction_minimal_change_iff
#print axioms multiplicativeReduction_minimal_change_iff
#print axioms splitReduction_minimal_change_iff
#print axioms residue_point_card_minimal_change
#print axioms minimalLocalPolynomial_change
#print axioms localPolynomial_eq_any_minimal
#print axioms localPolynomial_eq_of_minimal
#print axioms localPolynomial_map_ringEquiv

end EllipticFirstMoment.LocalModel
