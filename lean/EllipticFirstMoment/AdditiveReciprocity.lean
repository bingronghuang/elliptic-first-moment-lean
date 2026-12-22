import EllipticFirstMoment.CRTFourier

/-! The exact additive reciprocity identity used before character expansion. -/

namespace EllipticFirstMoment

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem additive_reciprocity (hc : m.Coprime n) (z : ℤ) :
    ZMod.stdAddChar (-((n : ZMod m)⁻¹ * (z : ZMod m))) =
      ZMod.stdAddChar ((m : ZMod n)⁻¹ * (z : ZMod n)) *
        ZMod.stdAddChar ((-z : ℤ) : ZMod (m * n)) := by
  rw [stdAddChar_crt hc]
  simp only [Int.cast_neg, map_neg, map_intCast, mul_neg]
  symm
  calc
    _ = ZMod.stdAddChar (-((n : ZMod m)⁻¹ * (z : ZMod m))) *
        (ZMod.stdAddChar ((m : ZMod n)⁻¹ * (z : ZMod n)) *
          ZMod.stdAddChar (-((m : ZMod n)⁻¹ * (z : ZMod n)))) := by ring
    _ = _ := by rw [← AddChar.map_add_eq_mul]; simp

theorem additive_reciprocity_exp (hc : m.Coprime n) (z : ℤ) :
    ZMod.stdAddChar (-((n : ZMod m)⁻¹ * (z : ZMod m))) =
      ZMod.stdAddChar ((m : ZMod n)⁻¹ * (z : ZMod n)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-z : ℤ) : ℂ) / ((m * n : ℕ) : ℂ)) := by
  rw [additive_reciprocity hc z, ZMod.stdAddChar_coe]

end EllipticFirstMoment
