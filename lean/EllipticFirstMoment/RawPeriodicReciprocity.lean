import EllipticFirstMoment.RawPeriodicPoisson
import EllipticFirstMoment.AdditiveReciprocity
import EllipticFirstMoment.RawLiftedCubicCharacter

set_option autoImplicit false

/-!
# Exact reciprocity for the original periodic cubic dual

The original unit condition on signed k is converted into coprimality
with Q=c|k|², retaining the hypothesis Coprime(c,r). The modular inverse
identity is proved from multiplication by units and the ZMod-specific
inverse uniqueness theorem, without a division-ring assumption.

The final identity keeps the actual normalized periodic Fourier factor,
Jacobi factor, reciprocal additive character and real cubic exponential.
Its nonunit-frequency zero branch remains explicit. No amplitude, Mellin
transform, estimate or principal projection is imported or assumed.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

/-- The signed integer and its natural absolute value have the same
square after casting into any ring. -/
theorem raw_signed_natAbs_sq_cast {R : Type*} [Ring R] (k : ℤ) :
    (k.natAbs : R) ^ 2 = (k : R) ^ 2 := by
  have hz : (k.natAbs : ℤ) ^ 2 = k ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  simpa only [Int.cast_pow, Int.cast_natCast] using
    congrArg (fun z : ℤ => (z : R)) hz

/-- The original k-unit restriction is the actual r,Q coprimality mask.
The coprimality of c and r is essential and is retained explicitly. -/
theorem raw_periodic_frequency_coprime_iff {c r : ℕ} (hcr : c.Coprime r) (k : ℤ) :
    r.Coprime (c * k.natAbs ^ 2) ↔ IsUnit (k : ZMod r) := by
  rw [raw_intCast_isUnit_iff_natAbs_coprime]
  constructor
  · intro h
    have hk : r.Coprime (k.natAbs ^ 2) := (Nat.coprime_mul_iff_right.mp h).2
    exact ((Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) r k.natAbs).mp hk).symm
  · intro h
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hcr.symm,
        (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) r k.natAbs).mpr h.symm⟩

/-- Identify the actual inverse of Q=c|k|² by proving that the proposed
inverse multiplies Q to one. No general inverse-of-product formula on
ZMod is used. This includes the one-element ring ZMod 1. -/
theorem raw_periodic_modulus_inv {c r : ℕ} (hcr : c.Coprime r)
    (k : ℤ) (hk : IsUnit (k : ZMod r)) :
    ((c * k.natAbs ^ 2 : ℕ) : ZMod r)⁻¹ =
      (c : ZMod r)⁻¹ * ((k : ZMod r)⁻¹) ^ 2 := by
  have hc : IsUnit (c : ZMod r) := (ZMod.isUnit_iff_coprime c r).mpr hcr
  apply ZMod.inv_eq_of_mul_eq_one r
  calc
    _ = ((c : ZMod r) * (c : ZMod r)⁻¹) *
        ((k : ZMod r) * (k : ZMod r)⁻¹) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, raw_signed_natAbs_sq_cast]
      ring
    _ = 1 := by
      rw [ZMod.mul_inv_of_unit _ hc, ZMod.mul_inv_of_unit _ hk]
      norm_num

/-- The exponential supplied by additive reciprocity is exactly the
original real phase, with signed h and k. No positivity is needed for
this equality of the two literal expressions. -/
theorem raw_periodic_reciprocity_exp_eq (c r : ℕ) (h k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((-(h ^ 3) : ℤ) : ℂ) /
      ((r * (c * k.natAbs ^ 2) : ℕ) : ℂ)) =
      Complex.exp
        (((-2 * Real.pi * (h : ℝ) ^ 3 /
          ((c : ℝ) * (r : ℝ) * (k : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) := by
  congr 1
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [raw_signed_natAbs_sq_cast]
  push_cast
  ring

/-- Reciprocity of the original modular phase for a nonzero signed k.
The reciprocal character is written in the order used by the actual
original character expansion. -/
theorem raw_periodic_cubic_phase_reciprocity {c r : ℕ} [NeZero c] [NeZero r]
    (hcr : c.Coprime r) (h k : ℤ) (hk : k ≠ 0) (hku : IsUnit (k : ZMod r)) :
    let Q := c * k.natAbs ^ 2
    letI : NeZero Q :=
      ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
    ZMod.stdAddChar
        (-(c : ZMod r)⁻¹ * (h : ZMod r) ^ 3 * ((k : ZMod r)⁻¹) ^ 2) =
      ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
        Complex.exp
          (((-2 * Real.pi * (h : ℝ) ^ 3 /
            ((c : ℝ) * (r : ℝ) * (k : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) := by
  let Q := c * k.natAbs ^ 2
  letI : NeZero Q :=
    ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
  have hrQ : r.Coprime Q := (raw_periodic_frequency_coprime_iff hcr k).mpr hku
  have harg : -(c : ZMod r)⁻¹ * (h : ZMod r) ^ 3 * ((k : ZMod r)⁻¹) ^ 2 =
      -((Q : ZMod r)⁻¹ * ((h ^ 3 : ℤ) : ZMod r)) := by
    rw [raw_periodic_modulus_inv hcr k hku, Int.cast_pow]
    ring
  rw [harg, additive_reciprocity_exp hrQ (h ^ 3), raw_periodic_reciprocity_exp_eq]
  congr 1
  congr 1
  rw [Int.cast_pow, mul_comm]

/-- The nonunit branch is exactly zero under the actual coprimality
mask. This statement does not need k≠0. -/
theorem raw_periodic_cubic_dual_zero_of_not_coprime {c r : ℕ} [NeZero c] [NeZero r]
    (hcr : c.Coprime r) (G : ZMod c → ZMod c → ℂ) (h k : ℤ)
    (hrQ : ¬ r.Coprime (c * k.natAbs ^ 2)) :
    periodicCubicDual (r := r) G h k = 0 := by
  have hku : ¬ IsUnit (k : ZMod r) :=
    fun hu => hrQ ((raw_periodic_frequency_coprime_iff hcr k).mpr hu)
  rw [periodicCubicDual, if_neg hku]

/-- Exact reciprocity for the original periodic dual. The original G
is passed once through normalizedPeriodicFourier; its Jacobi factor and
the full r,Q coprimality mask remain visible. -/
theorem raw_periodic_cubic_dual_reciprocity {c r : ℕ} [NeZero c] [NeZero r]
    (hcr : c.Coprime r) (G : ZMod c → ZMod c → ℂ) (h k : ℤ) (hk : k ≠ 0) :
    let Q := c * k.natAbs ^ 2
    letI : NeZero Q :=
      ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
    periodicCubicDual (r := r) G h k =
      if r.Coprime Q then
        normalizedPeriodicFourier G
            ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
          jacobiChar r ((c : ZMod r) * (k : ZMod r)) *
          ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
          Complex.exp
            (((-2 * Real.pi * (h : ℝ) ^ 3 /
              ((c : ℝ) * (r : ℝ) * (k : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I)
      else 0 := by
  let Q := c * k.natAbs ^ 2
  letI : NeZero Q :=
    ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
  dsimp only
  by_cases hku : IsUnit (k : ZMod r)
  · have hrQ : r.Coprime Q := (raw_periodic_frequency_coprime_iff hcr k).mpr hku
    rw [periodicCubicDual, if_pos hku, if_pos hrQ,
      raw_periodic_cubic_phase_reciprocity hcr h k hk hku,
      mul_comm (r : ZMod c)⁻¹ (h : ZMod c),
      mul_comm (r : ZMod c)⁻¹ (k : ZMod c)]
    ring
  · have hrQ : ¬ r.Coprime Q :=
      fun hu => hku ((raw_periodic_frequency_coprime_iff hcr k).mp hu)
    rw [periodicCubicDual, if_neg hku, if_neg hrQ]

#print axioms raw_signed_natAbs_sq_cast
#print axioms raw_periodic_frequency_coprime_iff
#print axioms raw_periodic_modulus_inv
#print axioms raw_periodic_reciprocity_exp_eq
#print axioms raw_periodic_cubic_phase_reciprocity
#print axioms raw_periodic_cubic_dual_zero_of_not_coprime
#print axioms raw_periodic_cubic_dual_reciprocity

end EllipticFirstMoment
