import EllipticFirstMoment.JacobiConductor

/-!
# The actual character supplied by quadratic reciprocity

For a positive integer `2^v*m` with odd `m`, this constructs the character
in the denominator variable from the genuine characters modulo four and
eight and the genuine Jacobi character modulo `m`.
-/

namespace EllipticFirstMoment

open DirichletCharacter

def complexModFourChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def complexModEightChar : DirichletCharacter ℂ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

noncomputable def reciprocityCharacter (v m : ℕ) [NeZero m] : DirichletCharacter ℂ (8 * m) :=
  (changeLevel (Nat.dvd_mul_right 8 m) complexModEightChar) ^ v *
    (changeLevel ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right 8 m)) complexModFourChar) ^
      (m / 2) *
    changeLevel (Nat.dvd_mul_left m 8) (jacobiChar m)

theorem jacobi_two_pow_mul_reciprocity (v m r : ℕ) (hm : Odd m) (hr : Odd r) :
    jacobiSym ((2 ^ v * m : ℕ) : ℤ) r =
      ZMod.χ₈ (r : ZMod 8) ^ v * ZMod.χ₄ (r : ZMod 4) ^ (m / 2) *
        jacobiSym (r : ℤ) m := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.at_two hr, jacobiSym.quadratic_reciprocity hm hr,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hr), ← pow_mul,
    Nat.mul_comm (r / 2) (m / 2)]
  ring

theorem reciprocityCharacter_apply (v m r : ℕ) [NeZero m]
    (hm : Odd m) (hr : Odd r) (hc : r.Coprime (8 * m)) :
    reciprocityCharacter v m (r : ZMod (8 * m)) =
      (jacobiSym ((2 ^ v * m : ℕ) : ℤ) r : ℂ) := by
  have hu : IsUnit (r : ZMod (8 * m)) := (ZMod.isUnit_iff_coprime r (8 * m)).mpr hc
  have hpow (χ : DirichletCharacter ℂ (8 * m)) (e : ℕ) :
      (χ ^ e) (r : ZMod (8 * m)) = χ (r : ZMod (8 * m)) ^ e := by
    simpa only [IsUnit.unit_spec] using MulChar.pow_apply_coe χ e hu.unit
  have he := jacobi_two_pow_mul_reciprocity v m r hm hr
  simp only [reciprocityCharacter, MulChar.mul_apply, hpow,
    changeLevel_apply_castHom_of_isUnit _ _ _ hu, map_natCast]
  change (ZMod.χ₈ (r : ZMod 8) : ℂ) ^ v * (ZMod.χ₄ (r : ZMod 4) : ℂ) ^ (m / 2) *
      jacobiChar m (r : ZMod m) = _
  rw [show (r : ZMod m) = ((r : ℤ) : ZMod m) by simp, jacobiChar_intCast]
  exact_mod_cast he.symm

#print axioms reciprocityCharacter_apply

end EllipticFirstMoment
