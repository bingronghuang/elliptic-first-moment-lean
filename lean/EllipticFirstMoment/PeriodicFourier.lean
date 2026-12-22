import EllipticFirstMoment.SquarefreeTransform

/-!
# The exact periodic finite transform

This is the finite identity `raw:finite-transform` with an arbitrary function
on the additional coprime residue ring. The cubic coefficient is identified
with the prime product in `SquarefreeTransform`.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable (r : ℕ) [NeZero r]

theorem jacobiChar_units_inv (u : (ZMod r)ˣ) :
    jacobiChar r ((u⁻¹ : (ZMod r)ˣ) : ZMod r) = jacobiChar r (u : ZMod r) := by
  calc
    _ = (jacobiChar r)⁻¹ (u : ZMod r) := by
      rw [MulChar.inv_apply, Ring.inverse_unit]
    _ = _ := by rw [(jacobiChar_isQuadratic r).inv]

theorem jacobiCubicCoefficient_fourier_scaled_unit
    (h : ZMod r) (v k : (ZMod r)ˣ) :
    (∑ a : ZMod r, ∑ b : ZMod r, jacobiCubicCoefficient r a b *
      ZMod.stdAddChar (((v⁻¹ : (ZMod r)ˣ) : ZMod r) *
        (h * a + (k : ZMod r) * b))) =
      (ArithmeticFunction.moebius r : ℂ) * (Real.sqrt r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar *
          jacobiChar r ((v : ZMod r) * (k : ZMod r)) *
          ZMod.stdAddChar (-((v⁻¹ : (ZMod r)ˣ) : ZMod r) * h ^ 3 *
            ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) := by
  have hphase : -((((v⁻¹ : (ZMod r)ˣ) : ZMod r) * h) ^ 3) *
      ((((v⁻¹ * k)⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) =
      -((v⁻¹ : (ZMod r)ˣ) : ZMod r) * h ^ 3 *
        ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2 := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    calc
      _ = -(((v⁻¹ : (ZMod r)ˣ) : ZMod r) * (v : ZMod r)) ^ 2 *
          ((v⁻¹ : (ZMod r)ˣ) : ZMod r) * h ^ 3 *
          ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2 := by ring
      _ = _ := by rw [v.inv_mul]; ring
  have he := jacobiCubicCoefficient_fourier_unit r
    (((v⁻¹ : (ZMod r)ˣ) : ZMod r) * h) (v⁻¹ * k)
  simpa only [Units.val_mul, map_mul, jacobiChar_units_inv, hphase,
    mul_add, mul_assoc] using he

variable {c : ℕ} [NeZero c]

/-- The unit-frequency identity exactly in the manuscript's phase and
character convention. No bound on the arbitrary periodic weight is needed. -/
theorem periodic_jacobiCubicCoefficient_fourier_unit (hc : c.Coprime r)
    (G : ZMod c → ZMod c → ℂ) (h k : ℤ) (hk : IsUnit (k : ZMod r)) :
    (∑ a : ZMod (c * r), ∑ b : ZMod (c * r),
      G (reduceLeft a) (reduceLeft b) *
        jacobiCubicCoefficient r (reduceRight a) (reduceRight b) *
        ZMod.stdAddChar ((h : ZMod (c * r)) * a + (k : ZMod (c * r)) * b)) =
      (∑ a : ZMod c, ∑ b : ZMod c, G a b *
        ZMod.stdAddChar ((r : ZMod c)⁻¹ * ((h : ZMod c) * a + (k : ZMod c) * b))) *
      ((ArithmeticFunction.moebius r : ℂ) * (Real.sqrt r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar *
          jacobiChar r ((c : ZMod r) * (k : ZMod r)) *
          ZMod.stdAddChar (-(c : ZMod r)⁻¹ * (h : ZMod r) ^ 3 *
            ((k : ZMod r)⁻¹) ^ 2)) := by
  rw [periodic_fourier_crt hc]
  congr 1
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime c r).mpr hc
  obtain ⟨u, hu⟩ := hk
  have he := jacobiCubicCoefficient_fourier_scaled_unit r (h : ZMod r) v u
  simpa only [← hv, ← hu, ZMod.inv_coe_unit] using he

/-- Vanishing for the remaining frequencies, with the same arbitrary
coprime periodic weight. -/
theorem periodic_jacobiCubicCoefficient_fourier_nonunit (hc : c.Coprime r)
    (hr : Squarefree r) (h6 : r.Coprime 6)
    (G : ZMod c → ZMod c → ℂ) (h k : ℤ) (hk : ¬ IsUnit (k : ZMod r)) :
    (∑ a : ZMod (c * r), ∑ b : ZMod (c * r),
      G (reduceLeft a) (reduceLeft b) *
        jacobiCubicCoefficient r (reduceRight a) (reduceRight b) *
        ZMod.stdAddChar ((h : ZMod (c * r)) * a + (k : ZMod (c * r)) * b)) = 0 := by
  rw [periodic_fourier_crt hc]
  let H : ZMod r := (c : ZMod r)⁻¹ * (h : ZMod r)
  let K : ZMod r := (c : ZMod r)⁻¹ * (k : ZMod r)
  have hK : ¬ IsUnit K := by
    intro hK
    exact hk (isUnit_of_mul_isUnit_right hK)
  have he := jacobiCubicCoefficient_fourier_nonunit r hr h6
    (H.val : ℤ) (K.val : ℤ) (by simpa only [Int.cast_natCast,
      ZMod.natCast_zmod_val] using hK)
  have hz : (∑ a : ZMod r, ∑ b : ZMod r, jacobiCubicCoefficient r a b *
      ZMod.stdAddChar ((c : ZMod r)⁻¹ * ((h : ZMod r) * a + (k : ZMod r) * b))) = 0 := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, H, K,
      mul_add, mul_assoc] using he
  rw [hz, mul_zero]

#print axioms periodic_jacobiCubicCoefficient_fourier_unit
#print axioms periodic_jacobiCubicCoefficient_fourier_nonunit

end EllipticFirstMoment
