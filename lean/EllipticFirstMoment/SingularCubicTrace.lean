import EllipticFirstMoment.LocalSecondMoment

/-!
# The exact trace of a singular short cubic

The existing `singular_short_iff` parametrizes every singular short cubic in
characteristic different from two and three. The character sum below is
computed directly from its double root, without a Hasse-bound assumption.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Removing the double root from a complete translated quadratic-character
sum leaves exactly the character of the tangent coefficient `3 * t`. -/
theorem cubicTrace_singular_parameter (hF : ringChar F ≠ 2) (t : F) :
    cubicTrace (-3 * t ^ 2) (2 * t ^ 3) = quadraticChar F (3 * t) := by
  have hfactor (x : F) :
      x ^ 3 + (-3 * t ^ 2) * x + 2 * t ^ 3 = (x - t) ^ 2 * (x + 2 * t) := by ring
  have hpoint (x : F) :
      quadraticChar F (x ^ 3 + (-3 * t ^ 2) * x + 2 * t ^ 3) =
        quadraticChar F (x + 2 * t) - if x = t then quadraticChar F (3 * t) else 0 := by
    by_cases hx : x = t
    · subst x
      rw [hfactor, show t + 2 * t = 3 * t by ring]
      simp
    · rw [hfactor, map_mul, map_pow, quadraticChar_sq_one (sub_ne_zero.mpr hx),
        one_mul, if_neg hx, sub_zero]
  have hsum : (∑ x : F, quadraticChar F (x + 2 * t)) = 0 := by
    calc
      _ = ∑ x : F, quadraticChar F x :=
        Equiv.sum_comp (Equiv.addRight (2 * t)) (quadraticChar F)
      _ = 0 := quadraticChar_sum_zero hF
  unfold cubicTrace
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, hsum]
  simp

/-- The formula includes the cusp `t = 0`; the remaining values are at
most one in absolute value because this is the actual quadratic character. -/
theorem cubicTrace_singular_parameter_abs_le_one (hF : ringChar F ≠ 2) (t : F) :
    |cubicTrace (-3 * t ^ 2) (2 * t ^ 3)| ≤ 1 := by
  rw [cubicTrace_singular_parameter hF]
  rcases quadraticChar_isQuadratic F (3 * t) with h | h | h <;> simp [h]

theorem cubicTrace_abs_le_one_of_singular (hF : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 = 0) : |cubicTrace a b| ≤ 1 := by
  obtain ⟨t, ha, hb⟩ := (singular_short_iff h2 h3 a b).mp hΔ
  rw [ha, hb]
  exact cubicTrace_singular_parameter_abs_le_one hF t

#print axioms cubicTrace_singular_parameter
#print axioms cubicTrace_singular_parameter_abs_le_one
#print axioms cubicTrace_abs_le_one_of_singular

end EllipticFirstMoment
