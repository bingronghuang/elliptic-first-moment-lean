import EllipticFirstMoment.YoungCubicMellinKernel

set_option autoImplicit false

/-!
# The actual cubic amplitude and its support

These statements concern the literal function, before Mellin convergence,
inversion, or an oscillatory integral estimate is introduced.
-/

namespace EllipticFirstMoment

open Set

noncomputable def youngCubicAmplitude (F : ℝ × ℝ → ℂ) (U V : ℝ) (q : ℚ)
    (z : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi * (z.1 ^ 3 / (z.2 * (q : ℝ)))) * Complex.I) *
    F (z.1 / U, z.2 / V)

theorem scaledPositiveBox_support {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hsupport : SupportedInPositiveBox L F) :
    Function.support (fun z : ℝ × ℝ => F (z.1 / U, z.2 / V)) ⊆
      (Icc (U / L) (U * L)) ×ˢ (Icc (V / L) (V * L)) := by
  intro z hz
  have h := hsupport hz
  constructor
  · constructor
    · simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hU).mp h.1.1
    · simpa only [mul_comm] using (div_le_iff₀ hU).mp h.1.2
  · constructor
    · simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hV).mp h.2.1
    · simpa only [mul_comm] using (div_le_iff₀ hV).mp h.2.2

theorem youngCubicAmplitude_support {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hsupport : SupportedInPositiveBox L F) (q : ℚ) :
    Function.support (youngCubicAmplitude F U V q) ⊆
      (Icc (U / L) (U * L)) ×ˢ (Icc (V / L) (V * L)) := by
  intro z hz
  apply scaledPositiveBox_support hU hV hsupport
  change F (z.1 / U, z.2 / V) ≠ 0
  intro hzero
  apply hz
  simp only [youngCubicAmplitude, hzero, mul_zero]

#print axioms youngCubicAmplitude
#print axioms scaledPositiveBox_support
#print axioms youngCubicAmplitude_support

end EllipticFirstMoment
