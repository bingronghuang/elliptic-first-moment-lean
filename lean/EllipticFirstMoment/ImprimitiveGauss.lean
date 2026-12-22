import EllipticFirstMoment.InducedGauss

/-!
# The exact imprimitive Gauss formula

This proves `raw:imprimitive-gauss` for mathlib's actual primitive character
and conductor. The proof combines the local vanishing argument, CRT and the
exact principal Gauss sum. There are no unproved analytic inputs.
-/

namespace EllipticFirstMoment

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- Positivity of the actual conductor, supplied by its proved divisor
relation with a nonzero level. -/
instance dirichletConductorNeZero (χ : DirichletCharacter ℂ q) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- The exact formula `τ(χ)=μ(q/f) χ*(q/f) τ(χ*)`, where `f` and `χ*` are
the actual conductor and primitive inducing character. -/
theorem imprimitive_gaussSum (χ : DirichletCharacter ℂ q) :
    gaussSum χ ZMod.stdAddChar =
      (ArithmeticFunction.moebius (q / χ.conductor) : ℂ) *
        χ.primitiveCharacter (q / χ.conductor : ℕ) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  let t := q / χ.conductor
  have ht : t ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level)
      (Nat.pos_of_ne_zero χ.conductor_ne_zero)).ne'
  haveI : NeZero t := ⟨ht⟩
  have hq : χ.conductor * t = q := Nat.mul_div_cancel' χ.conductor_dvd_level
  by_cases hc : t.Coprime χ.conductor
  · let χ' : DirichletCharacter ℂ (χ.conductor * t) :=
      changeLevel (Nat.dvd_mul_right χ.conductor t) χ.primitiveCharacter
    have hχ' : changeLevel (dvd_of_eq hq) χ' = χ := by
      dsimp only [χ']
      rw [← changeLevel_trans]
      exact χ.changeLevel_primitiveCharacter
    have he := gaussSum_changeLevel_eq_of_level_eq hq χ'
    rw [hχ'] at he
    rw [he]
    dsimp only [χ']
    rw [gaussSum_changeLevel_coprime hc.symm, gaussSum_one_eq_moebius]
    ring
  · have hzero : gaussSum χ ZMod.stdAddChar = 0 := by
      by_contra hτ
      exact hc (gaussSum_ne_zero_conductor_quotient χ hτ).2
    have hunit : ¬ IsUnit (t : ZMod χ.conductor) :=
      fun hu => hc ((ZMod.isUnit_iff_coprime t χ.conductor).mp hu)
    have hχzero : χ.primitiveCharacter (t : ZMod χ.conductor) = 0 :=
      MulChar.map_nonunit _ hunit
    change gaussSum χ ZMod.stdAddChar =
      (ArithmeticFunction.moebius t : ℂ) * χ.primitiveCharacter (t : ZMod χ.conductor) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar
    rw [hzero, hχzero, mul_zero, zero_mul]

#print axioms imprimitive_gaussSum

end EllipticFirstMoment
