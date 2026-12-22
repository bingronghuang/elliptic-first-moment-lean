import EllipticFirstMoment.SmallPrimePadicMinimality
import EllipticFirstMoment.SmallPrimeFinitePointCount
import EllipticFirstMoment.SmallPrimeEquationChange

/-! The actual residue field of the p-adic integers and the selected
integer model are identified with their explicit `ZMod p` reductions. -/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

instance integerCurve_padic_integral (V : WeierstrassCurve ℤ) :
    WeierstrassCurve.IsIntegral ℤ_[p] (V.map (Int.castRingHom ℚ_[p])) := by
  refine ⟨⟨V.map (Int.castRingHom ℤ_[p]), ?_⟩⟩
  ext <;> simp [WeierstrassCurve.baseChange]

theorem integerCurve_padic_integralModel (V : WeierstrassCurve ℤ) :
    integralModel ℤ_[p] (V.map (Int.castRingHom ℚ_[p])) =
      V.map (Int.castRingHom ℤ_[p]) := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
  change (integralModel ℤ_[p] (V.map (Int.castRingHom ℚ_[p]))).baseChange ℚ_[p] = _
  rw [baseChange_integralModel_eq]
  ext <;> simp

theorem integerCurve_padic_reduction (V : WeierstrassCurve ℤ)
    [WeierstrassCurve.IsMinimal ℤ_[p] (V.map (Int.castRingHom ℚ_[p]))] :
    ((V.map (Int.castRingHom ℚ_[p])).reduction ℤ_[p]).map
        PadicInt.residueField.toRingHom = V.map (Int.castRingHom (ZMod p)) := by
  rw [reduction, integerCurve_padic_integralModel]
  ext <;> simp

theorem selectedCurve_eq_actual_reduction (a b : ℤ) (hp : p = 2 ∨ p = 3)
    (hprim : PrimitiveAt p a b) :
    letI := selectedIntegralCurve_minimal a b hp hprim
    (((selectedIntegralCurve p a b).map (Int.castRingHom ℚ_[p])).reduction ℤ_[p]).map
      PadicInt.residueField.toRingHom = selectedCurve p a b := by
  letI := selectedIntegralCurve_minimal a b hp hprim
  rw [integerCurve_padic_reduction, selectedIntegralCurve_reduction]

theorem padic_residueField_card : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv]
  simp [Nat.card_eq_fintype_card]

theorem coefficientCurve_weierstrassCoefficient {R : Type*} (W : WeierstrassCurve R) :
    coefficientCurve (weierstrassCoefficient W) = W := by
  ext <;> simp [coefficientCurve, weierstrassCoefficient]

theorem residue_equation_count_eq_finite (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] :
    Nat.card {xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p] //
      (W.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2} =
        (affineSolutions p (weierstrassCoefficient
          ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).card := by
  rw [card_equationSolutions_map _ PadicInt.residueField]
  have hc := Nat.card_congr (affineSolutionsEquiv
    (weierstrassCoefficient ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)))
  simpa only [coefficientCurve_weierstrassCoefficient, Nat.card_eq_fintype_card,
    Fintype.card_coe] using hc

theorem padic_goodReduction_point_count (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] (hW : W.HasGoodReduction ℤ_[p]) :
    Nat.card (W.reduction ℤ_[p]).toAffine.Point =
      (affineSolutions p (weierstrassCoefficient
        ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).card + 1 := by
  classical
  let : (W.reduction ℤ_[p]).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (R := ℤ_[p])).mp hW
  let : Fintype (IsLocalRing.ResidueField ℤ_[p]) :=
    Fintype.ofEquiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  calc
    Nat.card (W.reduction ℤ_[p]).toAffine.Point =
        Nat.card (Option {xy : IsLocalRing.ResidueField ℤ_[p] ×
          IsLocalRing.ResidueField ℤ_[p] //
          (W.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2}) :=
      Nat.card_congr (W.reduction ℤ_[p]).toAffine.pointEquiv
    _ = Nat.card {xy : IsLocalRing.ResidueField ℤ_[p] ×
          IsLocalRing.ResidueField ℤ_[p] //
          (W.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2} + 1 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_option]
    _ = _ := congrArg (fun n : ℕ => n + 1) (residue_equation_count_eq_finite W)

theorem padic_goodReduction_trace (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] (hW : W.HasGoodReduction ℤ_[p]) :
    (p : ℤ) + 1 - Nat.card (W.reduction ℤ_[p]).toAffine.Point =
      finiteTrace p (weierstrassCoefficient
        ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) := by
  rw [padic_goodReduction_point_count W hW]
  simp only [finiteTrace, Nat.cast_add, Nat.cast_one]
  ring

#print axioms integerCurve_padic_integral
#print axioms integerCurve_padic_integralModel
#print axioms integerCurve_padic_reduction
#print axioms selectedCurve_eq_actual_reduction
#print axioms padic_residueField_card
#print axioms coefficientCurve_weierstrassCoefficient
#print axioms residue_equation_count_eq_finite
#print axioms padic_goodReduction_point_count
#print axioms padic_goodReduction_trace

end EllipticFirstMoment.SmallPrime
