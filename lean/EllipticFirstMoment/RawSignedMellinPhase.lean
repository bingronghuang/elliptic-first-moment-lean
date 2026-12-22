import EllipticFirstMoment.AdditiveReciprocity

set_option autoImplicit false

/-! # The rational phase denominator on either signed frequency branch

The positive Mellin variable n corresponds to h = ε L n, where ε is
an integer sign. The actual rational phase denominator is -ε Q/L³.
These exact identities retain the sign of the original exponential;
the absolute phase ratio is independent of ε. No estimate is assumed.
-/

namespace EllipticFirstMoment

def rawSignedPhaseDenominator (Q L : ℕ) (ε : ℤ) : ℚ :=
  -(ε : ℚ) * (Q : ℚ) / (L : ℚ) ^ 3

theorem rawSignedPhaseDenominator_realCast (Q L : ℕ) (ε : ℤ) :
    (rawSignedPhaseDenominator Q L ε : ℝ) =
      -(ε : ℝ) * (Q : ℝ) / (L : ℝ) ^ 3 := by
  simp only [rawSignedPhaseDenominator, Rat.cast_div, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow]

theorem rawSignedPhaseDenominator_ne_zero {Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    rawSignedPhaseDenominator Q L ε ≠ 0 := by
  have hQ' : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hL' : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rcases hε with rfl | rfl <;>
    simp [rawSignedPhaseDenominator, hQ', hL']

theorem rawSignedPhaseDenominator_abs (Q L : ℕ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    |(rawSignedPhaseDenominator Q L ε : ℝ)| = (Q : ℝ) / (L : ℝ) ^ 3 := by
  rw [rawSignedPhaseDenominator_realCast, abs_div, abs_mul, abs_neg]
  have hs : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  rw [hs, one_mul, abs_of_nonneg (Nat.cast_nonneg Q),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg L) 3)]

/-- The equality of real phase arguments, before exponentiation. -/
theorem rawSignedPhaseDenominator_phase {Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (n r : ℝ) (hr : r ≠ 0) :
    n ^ 3 / (r * (rawSignedPhaseDenominator Q L ε : ℝ)) =
      -((ε : ℝ) * (L : ℝ) * n) ^ 3 / (r * (Q : ℝ)) := by
  have hQ' : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [rawSignedPhaseDenominator_realCast]
  rcases hε with rfl | rfl <;> norm_num only [Int.cast_one, Int.cast_neg] <;>
    field_simp [hQ', hL', hr] <;> ring

/-- Exact compatibility with the original reciprocal additive phase.
The right side has the same complex normalization as additive_reciprocity_exp. -/
theorem rawSignedPhaseDenominator_exp {Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (n r : ℝ) (hr : r ≠ 0) :
    Complex.exp ((2 * Real.pi *
      (n ^ 3 / (r * (rawSignedPhaseDenominator Q L ε : ℝ))) : ℝ) * Complex.I) =
    Complex.exp (2 * Real.pi * Complex.I *
      ((-((ε : ℝ) * (L : ℝ) * n) ^ 3 : ℝ) : ℂ) /
        ((r * (Q : ℝ) : ℝ) : ℂ)) := by
  rw [rawSignedPhaseDenominator_phase hQ hL hε n r hr]
  congr 1
  push_cast
  ring

theorem rawSignedPhaseDenominator_ratio {Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (H P : ℝ) (hP : P ≠ 0) :
    (H / (L : ℝ)) ^ 3 / (P * |(rawSignedPhaseDenominator Q L ε : ℝ)|) =
      H ^ 3 / (P * (Q : ℝ)) := by
  have hQ' : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [rawSignedPhaseDenominator_abs Q L hε]
  field_simp

/-- The original Q=c|k|² and L=d₀e give the same ratio on both signs. -/
theorem rawSignedPhaseDenominator_original_ratio {c L : ℕ}
    (hc : 0 < c) (hL : 0 < L) (k : ℤ) (hk : k ≠ 0)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (H P : ℝ) (hP : P ≠ 0) :
    (H / (L : ℝ)) ^ 3 /
      (P * |(rawSignedPhaseDenominator (c * k.natAbs ^ 2) L ε : ℝ)|) =
      H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2) := by
  rw [rawSignedPhaseDenominator_ratio
    (mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)) hL hε H P hP]
  push_cast
  ring

/-- Additive reciprocity on the actual signed branch h=εLn. The
remaining real exponential is precisely the positive Young phase. -/
theorem raw_signed_additive_reciprocity {Q L r : ℕ}
    [NeZero Q] [NeZero r] (hL : 0 < L) (hrQ : r.Coprime Q)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    ZMod.stdAddChar (-((Q : ZMod r)⁻¹ *
      (((ε * (L : ℤ) * (n : ℤ)) ^ 3 : ℤ) : ZMod r))) =
    ZMod.stdAddChar ((r : ZMod Q)⁻¹ *
      (((ε * (L : ℤ) * (n : ℤ)) ^ 3 : ℤ) : ZMod Q)) *
      Complex.exp ((2 * Real.pi * ((n : ℝ) ^ 3 /
        ((r : ℝ) * (rawSignedPhaseDenominator Q L ε : ℝ))) : ℝ) * Complex.I) := by
  rw [additive_reciprocity_exp hrQ,
    rawSignedPhaseDenominator_exp (NeZero.pos Q) hL hε (n : ℝ) (r : ℝ)
      (Nat.cast_ne_zero.mpr (NeZero.ne r))]
  push_cast <;> rfl

#print axioms rawSignedPhaseDenominator
#print axioms rawSignedPhaseDenominator_realCast
#print axioms rawSignedPhaseDenominator_ne_zero
#print axioms rawSignedPhaseDenominator_abs
#print axioms rawSignedPhaseDenominator_phase
#print axioms rawSignedPhaseDenominator_exp
#print axioms rawSignedPhaseDenominator_ratio
#print axioms rawSignedPhaseDenominator_original_ratio
#print axioms raw_signed_additive_reciprocity

end EllipticFirstMoment
