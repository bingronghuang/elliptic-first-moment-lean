import EllipticFirstMoment.SmallPrimeFiniteReduction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The finite trace and actual points of a nonsingular reduction

The explicit finite solution set is identified with mathlib's affine
equation. For an elliptic reduction, `Affine.pointEquiv` then accounts for
the unique point at infinity. This is the point-count normalization used
in the good-reduction clause of `WeierstrassCurve.localPolynomial`.
-/

namespace EllipticFirstMoment.SmallPrime

theorem mem_affineSolutions_iff {p : ℕ} [NeZero p]
    (c : Fin 5 → ZMod p) (xy : ZMod p × ZMod p) :
    xy ∈ affineSolutions p c ↔ (coefficientCurve c).toAffine.Equation xy.1 xy.2 := by
  simp [affineSolutions, WeierstrassCurve.Affine.equation_iff, coefficientCurve]

noncomputable def affineSolutionsEquiv {p : ℕ} [NeZero p]
    (c : Fin 5 → ZMod p) :
    {xy : ZMod p × ZMod p // (coefficientCurve c).toAffine.Equation xy.1 xy.2} ≃
      ↥(affineSolutions p c) :=
  Equiv.subtypeEquivRight (fun xy => (mem_affineSolutions_iff c xy).symm)

theorem goodReduction_point_count {p : ℕ} [Fact p.Prime]
    (c : Fin 5 → ZMod p) [(coefficientCurve c).IsElliptic] :
    Nat.card (coefficientCurve c).toAffine.Point = (affineSolutions p c).card + 1 := by
  calc
    Nat.card (coefficientCurve c).toAffine.Point =
        Nat.card (Option ↥(affineSolutions p c)) :=
      Nat.card_congr ((coefficientCurve c).toAffine.pointEquiv.trans
        (affineSolutionsEquiv c).optionCongr)
    _ = (affineSolutions p c).card + 1 := by
      simp [Nat.card_eq_fintype_card]

theorem finiteTrace_eq_goodReduction_trace {p : ℕ} [Fact p.Prime]
    (c : Fin 5 → ZMod p) [(coefficientCurve c).IsElliptic] :
    finiteTrace p c = (p : ℤ) + 1 - Nat.card (coefficientCurve c).toAffine.Point := by
  rw [goodReduction_point_count]
  simp only [finiteTrace, Nat.cast_add, Nat.cast_one]
  ring

#print axioms mem_affineSolutions_iff
#print axioms goodReduction_point_count
#print axioms finiteTrace_eq_goodReduction_trace

end EllipticFirstMoment.SmallPrime
