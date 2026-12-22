import EllipticFirstMoment.SmallPrimeResidueModel
import EllipticFirstMoment.SmallPrimeNodePolynomial
import EllipticFirstMoment.SmallPrimeReductionCriteria

/-! Actual split multiplicative reduction expressed by the finite nodal
polynomial after the canonical residue-field isomorphism. -/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve Polynomial

theorem polynomial_splits_map_ringEquiv {K F : Type*} [Field K] [Field F]
    (e : K ≃+* F) (f : K[X]) : (f.map e.toRingHom).Splits ↔ f.Splits := by
  constructor
  · intro h
    have hid : (f.map e.toRingHom).map e.symm.toRingHom = f := by
      ext n
      simp
    simpa only [hid] using h.map e.symm.toRingHom
  · intro h
    exact h.map e.toRingHom

variable {p : ℕ} [Fact p.Prime]

theorem padic_nodePolynomial_eq (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] :
    nodePolynomial (weierstrassCoefficient
      ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) =
      Polynomial.map PadicInt.residueField.toRingHom
        (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
          (let I := W.integralModel ℤ_[p]
           C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
             C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄))) := by
  have h54 :
      PadicInt.residueField ((IsLocalRing.residue ℤ_[p]) (54 : ℤ_[p])) = (54 : ZMod p) := by
    change (PadicInt.residueField.toRingHom.comp (IsLocalRing.residue ℤ_[p]))
      (54 : ℤ_[p]) = (54 : ZMod p)
    exact map_ofNat _ 54
  have h3 :
      PadicInt.residueField ((IsLocalRing.residue ℤ_[p]) (3 : ℤ_[p])) = (3 : ZMod p) := by
    change (PadicInt.residueField.toRingHom.comp (IsLocalRing.residue ℤ_[p]))
      (3 : ℤ_[p]) = (3 : ZMod p)
    exact map_ofNat _ 3
  simp [nodePolynomial, coefficientCurve_weierstrassCoefficient, reduction, h54, h3]

theorem padic_splitReduction_iff (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] :
    W.HasSplitMultiplicativeReduction ℤ_[p] ↔
      W.HasMultiplicativeReduction ℤ_[p] ∧
        (nodePolynomial (weierstrassCoefficient
          ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).Splits := by
  rw [padic_nodePolynomial_eq, polynomial_splits_map_ringEquiv]
  constructor
  · intro h
    exact ⟨h.toHasMultiplicativeReduction, h.splitMultiplicativeReduction⟩
  · rintro ⟨hm, hs⟩
    exact { toHasMultiplicativeReduction := hm, splitMultiplicativeReduction := hs }

#print axioms polynomial_splits_map_ringEquiv
#print axioms padic_nodePolynomial_eq
#print axioms padic_splitReduction_iff

end EllipticFirstMoment.SmallPrime
