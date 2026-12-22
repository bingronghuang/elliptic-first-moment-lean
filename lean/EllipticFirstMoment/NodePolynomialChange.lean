import EllipticFirstMoment.SmallPrimeNodePolynomial
import EllipticFirstMoment.SmallPrimeResidueModel

set_option autoImplicit false

/-! Invariance of the actual nodal splitting polynomial under a change
of Weierstrass coordinates. This supplies the missing model comparison
at arbitrary residue characteristic. Development draft, not yet built. -/

namespace EllipticFirstMoment.LocalModel

open WeierstrassCurve SmallPrime

variable {K : Type*} [Field K]

/-- The tangent slope changes by `z ↦ u*z+s`. The other translation
parameters cancel from the polynomial, using `c4 = b2^2 - 24*b4`. -/
theorem nodeValue_variableChange (W : WeierstrassCurve K)
    (D : VariableChange K) (z : K) :
    nodeValue (weierstrassCoefficient (D • W)) z =
      (D.u : K)⁻¹ ^ 6 * nodeValue (weierstrassCoefficient W) ((D.u : K) * z + D.s) := by
  simp only [nodeValue, coefficientCurve_weierstrassCoefficient,
    variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val, WeierstrassCurve.c₄]
  field_simp
  ring

theorem nodeValue_variableChange_zero_iff (W : WeierstrassCurve K)
    (D : VariableChange K) (z : K) :
    nodeValue (weierstrassCoefficient (D • W)) z = 0 ↔
      nodeValue (weierstrassCoefficient W) ((D.u : K) * z + D.s) = 0 := by
  rw [nodeValue_variableChange]
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (6 : ℕ) ≠ 0),
    inv_eq_zero, Units.ne_zero, false_or]

theorem nodeValue_exists_zero_variableChange_iff (W : WeierstrassCurve K)
    (D : VariableChange K) :
    (∃ z, nodeValue (weierstrassCoefficient (D • W)) z = 0) ↔
      ∃ z, nodeValue (weierstrassCoefficient W) z = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(D.u : K) * z + D.s, (nodeValue_variableChange_zero_iff W D z).mp hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨(z - D.s) / (D.u : K), ?_⟩
    rw [nodeValue_variableChange_zero_iff]
    have heq : (D.u : K) * ((z - D.s) / (D.u : K)) + D.s = z := by
      field_simp <;> ring
    rwa [heq]

theorem nodePolynomial_splits_variableChange_iff (W : WeierstrassCurve K)
    (D : VariableChange K) (hc : W.c₄ ≠ 0) :
    (nodePolynomial (weierstrassCoefficient (D • W))).Splits ↔
      (nodePolynomial (weierstrassCoefficient W)).Splits := by
  have hc' : (D • W).c₄ ≠ 0 := by
    simpa only [variableChange_c₄, ne_eq, mul_eq_zero,
      pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0), Units.ne_zero, false_or] using hc
  rw [nodePolynomial_splits_iff_exists _
      (by simpa only [coefficientCurve_weierstrassCoefficient] using hc'),
    nodePolynomial_splits_iff_exists _
      (by simpa only [coefficientCurve_weierstrassCoefficient] using hc)]
  exact nodeValue_exists_zero_variableChange_iff W D

#print axioms nodeValue_variableChange
#print axioms nodeValue_variableChange_zero_iff
#print axioms nodeValue_exists_zero_variableChange_iff
#print axioms nodePolynomial_splits_variableChange_iff

end EllipticFirstMoment.LocalModel
