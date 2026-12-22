import EllipticFirstMoment.SmallPrimeSearch
import EllipticFirstMoment.Family
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# The finite division formulas as actual Weierstrass coordinate changes

This connects the integer divisibility and quotient objects with mathlib's
Weierstrass curves and variable-change action. Minimality is separate.
-/

namespace EllipticFirstMoment.SmallPrime

def integralDividedCurve (p : ℕ) (a b : ℤ) (u : Translation) : WeierstrassCurve ℤ :=
  ⟨dividedCoefficient p a b u 0, dividedCoefficient p a b u 1,
    dividedCoefficient p a b u 2, dividedCoefficient p a b u 3,
    dividedCoefficient p a b u 4⟩

def divisionChange (p : ℕ) (hp : 0 < p) (u : Translation) :
    WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne'), u.r, u.s, u.t⟩

theorem cast_dividedCoefficient {p : ℕ} (hp : 0 < p) (a b : ℤ) (u : Translation)
    (hu : Admissible p a b u) (i : Fin 5) :
    (dividedCoefficient p a b u i : ℚ) =
      (divisionNumerator a b u i : ℚ) / (p : ℚ) ^ denominatorExponent i := by
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hp.ne'))).mpr
  have h := Int.ediv_mul_cancel (hu i)
  exact_mod_cast h

theorem divisionChange_eq_integralDividedCurve {p : ℕ} (hp : 0 < p)
    (a b : ℤ) (u : Translation) (hu : Admissible p a b u) :
    divisionChange p hp u • (ShortModel.curve ⟨a, b⟩) =
      (integralDividedCurve p a b u).map (Int.castRingHom ℚ) := by
  ext <;>
    simp only [WeierstrassCurve.variableChange_def, divisionChange, ShortModel.curve,
      integralDividedCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      Int.coe_castRingHom, Units.val_inv_eq_inv_val, Units.val_mk0]
  all_goals rw [cast_dividedCoefficient hp a b u hu]
  all_goals simp [divisionNumerator, denominatorExponent, div_eq_mul_inv]
  all_goals ring

theorem shortCurve_c4 (a b : ℤ) : (ShortModel.curve ⟨a, b⟩).c₄ = -48 * (a : ℚ) := by
  simp [ShortModel.curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

theorem shortCurve_c6 (a b : ℤ) : (ShortModel.curve ⟨a, b⟩).c₆ = -864 * (b : ℚ) := by
  simp [ShortModel.curve, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

noncomputable def selectedCurve (p : ℕ) (a b : ℤ) : WeierstrassCurve (ZMod p) :=
  ⟨selectedReduction p a b 0, selectedReduction p a b 1,
    selectedReduction p a b 2, selectedReduction p a b 3,
    selectedReduction p a b 4⟩

theorem selectedCurve_congr {p : ℕ} (hp : 0 < p) {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    selectedCurve p a b = selectedCurve p a' b' := by
  unfold selectedCurve
  rw [selectedReduction_congr hp ha hb]

theorem selectedCurve_some {p : ℕ} {a b : ℤ} {c : Candidate p}
    (hc : canonicalCandidate p a b = some c) :
    selectedCurve p a b =
      (integralDividedCurve p a b (candidateTranslation c)).map (Int.castRingHom (ZMod p)) := by
  ext <;> simp [selectedCurve, selectedReduction, hc, integralDividedCurve]

theorem selectedCurve_none {p : ℕ} {a b : ℤ}
    (hc : canonicalCandidate p a b = none) :
    selectedCurve p a b = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p)) := by
  ext <;> simp [selectedCurve, selectedReduction, hc, originalCoefficient]

#print axioms cast_dividedCoefficient
#print axioms divisionChange_eq_integralDividedCurve
#print axioms shortCurve_c4
#print axioms shortCurve_c6
#print axioms selectedCurve_congr
#print axioms selectedCurve_some
#print axioms selectedCurve_none

end EllipticFirstMoment.SmallPrime
