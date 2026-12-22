import EllipticFirstMoment.SquarefreeGauss
import EllipticFirstMoment.DirichletConductor
import Mathlib.NumberTheory.DirichletCharacter.GaussSum

/-!
# Vanishing of imprimitive Gauss sums at prime powers

This proves the local conductor restriction used in `lf:conductor-fiber`
directly by additive translation. It uses actual induced characters and does
not assume the global imprimitive Gauss formula.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

theorem gaussSum_eq_zero_of_add_period {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ZMod q) (ht : t ≠ 0)
    (hperiod : ∀ x : ZMod q, χ (x + t) = χ x) :
    gaussSum χ ZMod.stdAddChar = 0 := by
  have hchar : ZMod.stdAddChar t ≠ (1 : ℂ) := by
    intro he
    apply ht
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using he
  have he : gaussSum χ ZMod.stdAddChar =
      ZMod.stdAddChar t * gaussSum χ ZMod.stdAddChar := by
    unfold gaussSum
    calc
      _ = ∑ x : ZMod q, χ (x + t) * ZMod.stdAddChar (x + t) :=
        (Equiv.sum_comp (Equiv.addRight t)
          (fun x : ZMod q => χ x * ZMod.stdAddChar x)).symm
      _ = _ := by
        simp only [hperiod, AddChar.map_add_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  have hz : (1 - ZMod.stdAddChar t) * gaussSum χ ZMod.stdAddChar = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hchar.symm)

/-- Reduction between two positive powers of the same base preserves
invertibility, since both unit conditions are coprimality to that base. -/
theorem isUnit_castHom_pow_iff (p a b : ℕ) [NeZero p]
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (x : ZMod (p ^ b)) :
    IsUnit (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x) ↔ IsUnit x := by
  have hx : x = (x.val : ZMod (p ^ b)) := by simp
  rw [hx, map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff ha, Nat.coprime_pow_right_iff hb]

/-- For positive powers of one base, induction of a character is its
pointwise composition with reduction even at nonunits. -/
theorem changeLevel_pow_apply (p a b : ℕ) [NeZero p]
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (χ : DirichletCharacter ℂ (p ^ a)) (x : ZMod (p ^ b)) :
    changeLevel (pow_dvd_pow p hab) χ x =
      χ (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [changeLevel_eq_cast_of_dvd]
    rfl
  · have hx' : ¬ IsUnit (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x) :=
      fun he => hx ((isUnit_castHom_pow_iff p a b ha hb hab x).mp he)
    rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx']

/-- A character modulo `p^(a+2)` that factors through the preceding power
has zero standard Gauss sum. -/
theorem primePower_gaussSum_eq_zero (p a : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ (p ^ (a + 2)))
    (hχ : χ.FactorsThrough (p ^ (a + 1))) :
    gaussSum χ ZMod.stdAddChar = 0 := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ (a + 1) < p ^ (a + 2) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have ht : (p ^ (a + 1) : ZMod (p ^ (a + 2))) ≠ 0 := by
    rw [← Nat.cast_pow]
    intro he
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) hlt
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
  apply gaussSum_eq_zero_of_add_period χ _ ht
  intro x
  obtain ⟨hd, χ₀, rfl⟩ := hχ
  have hh : hd = pow_dvd_pow p (show a + 1 ≤ a + 2 by omega) := rfl
  subst hd
  rw [changeLevel_pow_apply p (a + 1) (a + 2) (by omega) (by omega) (by omega),
    changeLevel_pow_apply p (a + 1) (a + 2) (by omega) (by omega) (by omega)]
  simp only [map_add, map_pow, map_natCast, ← Nat.cast_pow,
    ZMod.natCast_self, add_zero]

/-- At a prime power of exponent at least two, nonzero Gauss sum forces
the actual character to be primitive. This is the high-exponent alternative
of `a=b` or `(a,b)=(1,0)` in the manuscript. -/
theorem primePower_isPrimitive_of_gaussSum_ne_zero (p a : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ (p ^ (a + 2)))
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) : χ.IsPrimitive := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb, hf⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  by_contra hprim
  have hne : b ≠ a + 2 := by
    intro he
    apply hprim
    exact hf.trans (congrArg (p ^ ·) he)
  have hle : b ≤ a + 1 := by omega
  have hfactor : χ.FactorsThrough (p ^ (a + 1)) :=
    χ.factorsThrough_conductor.mono χ
      (hf ▸ pow_dvd_pow p hle) (pow_dvd_pow p (by omega))
  exact hτ (primePower_gaussSum_eq_zero p a χ hfactor)

#print axioms changeLevel_pow_apply
#print axioms primePower_gaussSum_eq_zero
#print axioms primePower_isPrimitive_of_gaussSum_ne_zero

end EllipticFirstMoment
