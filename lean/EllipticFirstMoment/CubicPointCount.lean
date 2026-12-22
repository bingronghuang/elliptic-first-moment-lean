import EllipticFirstMoment.LocalRowMoment

/-!
# Actual finite point counts for short cubic equations

The affine solutions are counted in the finite field itself. Adding the
unique point at infinity gives the ordinary projective point count for the
short Weierstrass equation. Its difference from `q + 1` is the existing
integer `cubicTrace`.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def cubicAffineSolutions (a b : F) : Finset (F × F) :=
  Finset.univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)

def cubicProjectivePointCount (a b : F) : ℕ := (cubicAffineSolutions a b).card + 1

/-- An equivalent count using the actual set of solutions, with one point
at infinity adjoined. -/
theorem cubicProjectivePointCount_eq_card_points (a b : F) :
    cubicProjectivePointCount a b =
      Nat.card (Option {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b}) := by
  classical
  simp only [cubicProjectivePointCount, cubicAffineSolutions,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

theorem cubicAffineSolutions_card (hF : ringChar F ≠ 2) (a b : F) :
    ((cubicAffineSolutions a b).card : ℤ) = (Fintype.card F : ℤ) - cubicTrace a b := by
  have hcard : ((cubicAffineSolutions a b).card : ℤ) =
      ∑ x : F, ∑ y : F, if y ^ 2 = x ^ 3 + a * x + b then (1 : ℤ) else 0 := by
    simp only [cubicAffineSolutions, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [hcard]
  simp_rw [sum_square_eq_indicator hF]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, cubicTrace]
  ring

/-- This is the precise point-count normalization used in the Hasse input. -/
theorem cubicTrace_eq_pointCount (hF : ringChar F ≠ 2) (a b : F) :
    cubicTrace a b = (Fintype.card F : ℤ) + 1 - cubicProjectivePointCount a b := by
  rw [cubicProjectivePointCount, Nat.cast_add, Nat.cast_one,
    cubicAffineSolutions_card hF]
  ring

#print axioms cubicAffineSolutions
#print axioms cubicProjectivePointCount
#print axioms cubicProjectivePointCount_eq_card_points
#print axioms cubicAffineSolutions_card
#print axioms cubicTrace_eq_pointCount

end EllipticFirstMoment
