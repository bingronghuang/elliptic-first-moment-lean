import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The character constant on a signed integer frequency branch

This algebraic factor is shared by the finite lattice identity and the
analytic Mellin estimate. Its definition and bound do not depend on a
Mellin kernel estimate, inversion, or any mean-square input.
-/

namespace EllipticFirstMoment.RawMellin

/-- The constant left by h = d₀ e ε_H z in the positive-character convention.
The residue a will be specialized to d₀³/d in the original block. -/
noncomputable def signedCharacterWeight {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a e : ℕ) (εH : ℤ) : ℂ :=
  star (χ (a : ZMod q)) * (star (χ (e : ZMod q))) ^ 3 *
    (star (χ (εH : ZMod q))) ^ 3

/-- Unit assumptions on a,e and the sign restriction ε_H=±1 are unnecessary
for this upper bound; arbitrary residues already have norm at most one. -/
theorem signedCharacterWeight_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a e : ℕ) (εH : ℤ) :
    ‖signedCharacterWeight χ a e εH‖ ≤ 1 := by
  have he : ‖χ (e : ZMod q)‖ ^ 3 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
  have hεH : ‖χ (εH : ZMod q)‖ ^ 3 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
  simp only [signedCharacterWeight, norm_mul, norm_star, norm_pow]
  calc
    _ ≤ (1 : ℝ) * 1 * 1 :=
      mul_le_mul
        (mul_le_mul (χ.norm_le_one _) he (pow_nonneg (norm_nonneg _) _) zero_le_one)
        hεH (pow_nonneg (norm_nonneg _) _) (by norm_num)
    _ = 1 := by ring

#print axioms signedCharacterWeight
#print axioms signedCharacterWeight_norm_le

end EllipticFirstMoment.RawMellin
