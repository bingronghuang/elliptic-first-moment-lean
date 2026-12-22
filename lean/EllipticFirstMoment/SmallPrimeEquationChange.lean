import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

/-!
# All affine equation solutions under a Weierstrass change

These equivalences include singular equation solutions. This is the
point-count invariance needed for both good and bad finite reductions.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {K : Type*} [Field K]

def equationValue (W : WeierstrassCurve K) (x y : K) : K :=
  y ^ 2 + W.a₁ * x * y + W.a₃ * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

theorem equationValue_eq_zero (W : WeierstrassCurve K) (x y : K) :
    equationValue W x y = 0 ↔ W.toAffine.Equation x y :=
  (WeierstrassCurve.Affine.equation_iff' (W := W.toAffine) x y).symm

def equationCoordinateEquiv (C : VariableChange K) : K × K ≃ K × K where
  toFun xy := ((C.u : K) ^ 2 * xy.1 + C.r,
    (C.u : K) ^ 3 * xy.2 + (C.u : K) ^ 2 * C.s * xy.1 + C.t)
  invFun xy := ((xy.1 - C.r) / (C.u : K) ^ 2,
    (xy.2 - C.s * (xy.1 - C.r) - C.t) / (C.u : K) ^ 3)
  left_inv xy := by
    ext <;> dsimp
    all_goals field_simp
    all_goals ring
  right_inv xy := by
    ext <;> dsimp
    all_goals field_simp
    all_goals ring

theorem equationValue_change (W : WeierstrassCurve K) (C : VariableChange K)
    (x y : K) :
    equationValue W ((C.u : K) ^ 2 * x + C.r)
      ((C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t) =
        (C.u : K) ^ 6 * equationValue (C • W) x y := by
  simp only [equationValue, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem equation_change_iff (W : WeierstrassCurve K) (C : VariableChange K)
    (xy : K × K) :
    W.toAffine.Equation (equationCoordinateEquiv C xy).1
      (equationCoordinateEquiv C xy).2 ↔ (C • W).toAffine.Equation xy.1 xy.2 := by
  rw [← equationValue_eq_zero, ← equationValue_eq_zero]
  change equationValue W ((C.u : K) ^ 2 * xy.1 + C.r)
      ((C.u : K) ^ 3 * xy.2 + (C.u : K) ^ 2 * C.s * xy.1 + C.t) = 0 ↔ _
  rw [equationValue_change]
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (6 : ℕ) ≠ 0),
    Units.ne_zero, false_or]

def equationSolutionsEquiv (W : WeierstrassCurve K) (C : VariableChange K) :
    {xy : K × K // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : K × K // W.toAffine.Equation xy.1 xy.2} :=
  (equationCoordinateEquiv C).subtypeEquiv (fun xy => (equation_change_iff W C xy).symm)

theorem card_equationSolutions_change (W : WeierstrassCurve K) (C : VariableChange K) :
    Nat.card {xy : K × K // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : K × K // W.toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (equationSolutionsEquiv W C)

theorem discriminant_zero_change_iff (W : WeierstrassCurve K) (C : VariableChange K) :
    (C • W).Δ = 0 ↔ W.Δ = 0 := by
  simp [variableChange_Δ]

def equationSolutionsMapEquiv {F : Type*} [Field F]
    (W : WeierstrassCurve K) (e : K ≃+* F) :
    {xy : K × K // W.toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // (W.map e.toRingHom).toAffine.Equation xy.1 xy.2} :=
  (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv (fun xy =>
    (WeierstrassCurve.Affine.map_equation W.toAffine (f := e.toRingHom)
      e.injective xy.1 xy.2).symm)

theorem card_equationSolutions_map {F : Type*} [Field F]
    (W : WeierstrassCurve K) (e : K ≃+* F) :
    Nat.card {xy : K × K // W.toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // (W.map e.toRingHom).toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (equationSolutionsMapEquiv W e)

#print axioms equationValue_eq_zero
#print axioms equationCoordinateEquiv
#print axioms equationValue_change
#print axioms equation_change_iff
#print axioms equationSolutionsEquiv
#print axioms card_equationSolutions_change
#print axioms discriminant_zero_change_iff
#print axioms equationSolutionsMapEquiv
#print axioms card_equationSolutions_map

end EllipticFirstMoment.SmallPrime
