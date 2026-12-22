import EllipticFirstMoment.ImprimitiveGauss
import EllipticFirstMoment.PeriodicParseval
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas

/-! # The norm of the actual Dirichlet Gauss sum

Parseval and the primitive Gauss transformation prove the primitive norm.
The exact imprimitive formula then gives the bound for every character.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

variable {q : ℕ} [NeZero q]

theorem primitive_gaussSum_norm_sq (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  have hshift (h : ZMod q) :
      (∑ a : ZMod q, χ a * ZMod.stdAddChar (h * a)) =
        χ⁻¹ h * gaussSum χ ZMod.stdAddChar :=
    gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ h
  have hinv (a : ZMod q) : ‖χ⁻¹ a‖ = ‖χ a‖ := by
    rw [← MulChar.star_apply']
    exact norm_star _
  have hp := standardAddChar_parseval χ
  simp_rw [hshift, norm_mul, mul_pow, hinv] at hp
  rw [← Finset.sum_mul] at hp
  have hmass : 0 < ∑ a : ZMod q, ‖χ a‖ ^ 2 := by
    have hle := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (ZMod q))) =>
      sq_nonneg ‖χ a‖) (Finset.mem_univ (1 : ZMod q))
    have hterm : (0 : ℝ) < ‖χ (1 : ZMod q)‖ ^ 2 := by simp
    exact hterm.trans_le hle
  apply mul_right_cancel₀ hmass.ne'
  exact (mul_comm _ _).trans hp

theorem primitive_gaussSum_norm (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  rw [← primitive_gaussSum_norm_sq χ hχ, Real.sqrt_sq (norm_nonneg _)]

theorem dirichlet_gaussSum_norm_le_sqrt_conductor (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  rw [imprimitive_gaussSum χ, norm_mul, norm_mul,
    primitive_gaussSum_norm χ.primitiveCharacter χ.primitiveCharacter_isPrimitive]
  have hmu : ‖(ArithmeticFunction.moebius (q / χ.conductor) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / χ.conductor))
  have hchar := χ.primitiveCharacter.norm_le_one (q / χ.conductor : ℕ)
  have hprod :
      ‖(ArithmeticFunction.moebius (q / χ.conductor) : ℂ)‖ *
        ‖χ.primitiveCharacter (q / χ.conductor : ℕ)‖ ≤ 1 := by
    nlinarith [norm_nonneg (χ.primitiveCharacter (q / χ.conductor : ℕ))]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg χ.conductor)

theorem dirichlet_gaussSum_norm_le_sqrt_level (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt q := by
  exact (dirichlet_gaussSum_norm_le_sqrt_conductor χ).trans
    (Real.sqrt_le_sqrt (by exact_mod_cast
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level)))

#print axioms primitive_gaussSum_norm
#print axioms dirichlet_gaussSum_norm_le_sqrt_level

end EllipticFirstMoment
