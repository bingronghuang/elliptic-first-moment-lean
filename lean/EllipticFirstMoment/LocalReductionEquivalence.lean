import EllipticFirstMoment.LocalModelEquivalence
import EllipticFirstMoment.SmallPrimeSplitReduction
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

set_option autoImplicit false

/-!
# Reduction data under compatible local-field isomorphisms

The point-count comparison uses an explicit equivalence of equation
solutions and the point at infinity. The polynomial below is exactly
the expression used by mathlib for a specified minimal model.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.LocalModel

open WeierstrassCurve Polynomial
open EllipticFirstMoment.SmallPrime

theorem nodePolynomial_map {A B : Type*} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) (f : A →+* B) :
    nodePolynomial (weierstrassCoefficient (W.map f)) =
      (nodePolynomial (weierstrassCoefficient W)).map f := by
  have h54 : f (54 : A) = (54 : B) := map_ofNat f 54
  have h3 : f (3 : A) = (3 : B) := map_ofNat f 3
  simp [nodePolynomial, coefficientCurve_weierstrassCoefficient, h54, h3]

theorem point_card_map {A B : Type*} [Field A] [Field B]
    (W : WeierstrassCurve A) [W.IsElliptic] (e : A ≃+* B) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr (W.toAffine.pointEquiv.trans
    ((equationSolutionsMapEquiv W e).optionCongr.trans
      (W.map e.toRingHom).toAffine.pointEquiv.symm))

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

theorem splitReduction_iff_node (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] :
    W.HasSplitMultiplicativeReduction R ↔
      W.HasMultiplicativeReduction R ∧
        (nodePolynomial (weierstrassCoefficient (W.reduction R))).Splits := by
  have hpoly : nodePolynomial (weierstrassCoefficient (W.reduction R)) =
      Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (let I := W.integralModel R
         C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
           C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    have h54 : (IsLocalRing.residue R) (54 : R) =
        (54 : IsLocalRing.ResidueField R) := map_ofNat _ 54
    have h3 : (IsLocalRing.residue R) (3 : R) =
        (3 : IsLocalRing.ResidueField R) := map_ofNat _ 3
    simp [nodePolynomial, coefficientCurve_weierstrassCoefficient, reduction, h54, h3]
  rw [hpoly]
  constructor
  · intro hW
    exact ⟨hW.toHasMultiplicativeReduction, hW.splitMultiplicativeReduction⟩
  · rintro ⟨hm, hs⟩
    exact { toHasMultiplicativeReduction := hm, splitMultiplicativeReduction := hs }

variable (eR : R ≃+* S) (eK : K ≃+* L)
  (h : ∀ r : R, eK (algebraMap R K r) = algebraMap S L (eR r))

include eR eK h in
theorem hasSplitMultiplicativeReduction_map_iff (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal S (W.map eK.toRingHom)] :
    (W.map eK.toRingHom).HasSplitMultiplicativeReduction S ↔
      W.HasSplitMultiplicativeReduction R := by
  rw [splitReduction_iff_node, splitReduction_iff_node,
    hasMultiplicativeReduction_map_iff eR eK h, reduction_map eR eK h,
    nodePolynomial_map, polynomial_splits_map_ringEquiv]

include eR eK h in
theorem residue_point_card_map (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal S (W.map eK.toRingHom)]
    (hg : W.HasGoodReduction R) :
    Nat.card (W.reduction R).toAffine.Point =
      Nat.card ((W.map eK.toRingHom).reduction S).toAffine.Point := by
  letI : (W.reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp hg
  rw [reduction_map eR eK h]
  exact point_card_map (W.reduction R) (IsLocalRing.ResidueField.mapEquiv eR)

open scoped Classical in
noncomputable def minimalLocalPolynomial (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W] : ℤ[X] :=
  let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
  let a : ℤ := q + 1 - Nat.card (W.reduction R).toAffine.Point
  if W.HasGoodReduction R then 1 - C a * X + C q * X ^ 2
  else if W.HasSplitMultiplicativeReduction R then 1 - X
  else if W.HasMultiplicativeReduction R then 1 + X
  else 1

theorem localPolynomial_eq_minimalLocalPolynomial (W : WeierstrassCurve K) :
    W.localPolynomial R = minimalLocalPolynomial R (W.minimal R) := rfl

include eR eK h in
theorem minimalLocalPolynomial_map (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W]
    [WeierstrassCurve.IsMinimal S (W.map eK.toRingHom)] :
    minimalLocalPolynomial S (W.map eK.toRingHom) = minimalLocalPolynomial R W := by
  classical
  have hcard : Nat.card (IsLocalRing.ResidueField R) =
      Nat.card (IsLocalRing.ResidueField S) :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eR).toEquiv
  unfold minimalLocalPolynomial
  rw [hasGoodReduction_map_iff eR eK h,
    hasSplitMultiplicativeReduction_map_iff eR eK h,
    hasMultiplicativeReduction_map_iff eR eK h, ← hcard]
  by_cases hg : W.HasGoodReduction R
  · rw [if_pos hg, if_pos hg, residue_point_card_map eR eK h W hg]
  · rw [if_neg hg, if_neg hg]

#print axioms nodePolynomial_map
#print axioms point_card_map
#print axioms splitReduction_iff_node
#print axioms hasSplitMultiplicativeReduction_map_iff
#print axioms residue_point_card_map
#print axioms localPolynomial_eq_minimalLocalPolynomial
#print axioms minimalLocalPolynomial_map

end EllipticFirstMoment.LocalModel
