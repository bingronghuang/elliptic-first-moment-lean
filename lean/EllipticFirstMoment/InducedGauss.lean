import EllipticFirstMoment.GaussConductor

/-! # Exact Gauss sums after induction to a coprime additional modulus -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem changeLevel_apply_castHom_of_isUnit (hd : m ∣ n)
    (χ : DirichletCharacter ℂ m) (x : ZMod n) (hx : IsUnit x) :
    changeLevel hd χ x = χ (ZMod.castHom hd (ZMod m) x) := by
  obtain ⟨u, rfl⟩ := hx
  exact changeLevel_eq_cast_of_dvd χ hd u

theorem crtLeftChar_changeLevel (hc : m.Coprime n) (χ : DirichletCharacter ℂ m) :
    crtLeftChar hc (changeLevel (Nat.dvd_mul_right m n) χ) = χ := by
  apply MulChar.ext
  intro u
  change changeLevel (Nat.dvd_mul_right m n) χ
    ((ZMod.chineseRemainder hc).symm ((u : ZMod m), 1)) = χ (u : ZMod m)
  have hu : IsUnit ((ZMod.chineseRemainder hc).symm ((u : ZMod m), 1)) :=
    (Prod.isUnit_iff.mpr ⟨u.isUnit, isUnit_one⟩).map (ZMod.chineseRemainder hc).symm
  rw [changeLevel_apply_castHom_of_isUnit _ _ _ hu]
  exact congrArg χ (reduceLeft_chineseRemainder_symm hc (u : ZMod m) 1)

theorem crtRightChar_changeLevel (hc : m.Coprime n) (χ : DirichletCharacter ℂ m) :
    crtRightChar hc (changeLevel (Nat.dvd_mul_right m n) χ) = 1 := by
  apply MulChar.ext
  intro u
  change changeLevel (Nat.dvd_mul_right m n) χ
    ((ZMod.chineseRemainder hc).symm (1, (u : ZMod n))) = (1 : DirichletCharacter ℂ n) u
  have hu : IsUnit ((ZMod.chineseRemainder hc).symm (1, (u : ZMod n))) :=
    (Prod.isUnit_iff.mpr ⟨isUnit_one, u.isUnit⟩).map (ZMod.chineseRemainder hc).symm
  rw [changeLevel_apply_castHom_of_isUnit _ _ _ hu]
  change χ (reduceLeft ((ZMod.chineseRemainder hc).symm (1, (u : ZMod n)))) = _
  rw [reduceLeft_chineseRemainder_symm, map_one, MulChar.one_apply_coe]

theorem gaussSum_one_mulShift_unit (s : ℕ) [NeZero s] (u : (ZMod s)ˣ) :
    gaussSum (1 : DirichletCharacter ℂ s) (ZMod.stdAddChar.mulShift (u : ZMod s)) =
      gaussSum (1 : DirichletCharacter ℂ s) ZMod.stdAddChar := by
  rw [gaussSum_mulShift_eq, inv_one, MulChar.one_apply_coe, one_mul]

theorem gaussSum_changeLevel_coprime (hc : m.Coprime n) (χ : DirichletCharacter ℂ m) :
    gaussSum (changeLevel (Nat.dvd_mul_right m n) χ) ZMod.stdAddChar =
      χ (n : ZMod m) * gaussSum χ ZMod.stdAddChar *
        gaussSum (1 : DirichletCharacter ℂ n) ZMod.stdAddChar := by
  rw [dirichlet_gaussSum_crt hc, crtLeftChar_changeLevel, crtRightChar_changeLevel]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hc.symm
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime m n).mpr hc
  rw [← hu, ← hv, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
    gaussSum_one_mulShift_unit, gaussSum_mulShift_eq]
  have hi : χ⁻¹ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = χ (u : ZMod m) := by
    rw [MulChar.inv_apply, Ring.inverse_unit, inv_inv]
  rw [hi]

theorem gaussSum_one_coprime (hc : m.Coprime n) :
    gaussSum (1 : DirichletCharacter ℂ (m * n)) ZMod.stdAddChar =
      gaussSum (1 : DirichletCharacter ℂ m) ZMod.stdAddChar *
        gaussSum (1 : DirichletCharacter ℂ n) ZMod.stdAddChar := by
  have he := gaussSum_changeLevel_coprime hc (1 : DirichletCharacter ℂ m)
  simpa only [changeLevel_one, MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr hc.symm),
    one_mul] using he

theorem gaussSum_one_prime (p : ℕ) [Fact p.Prime] :
    gaussSum (1 : DirichletCharacter ℂ p) ZMod.stdAddChar = -1 := by
  apply gaussSum_one_left
  intro he
  have hz : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
    rw [he]
    rfl
  exact one_ne_zero (ZMod.injective_stdAddChar hz)

theorem gaussSum_one_squarefree (s : ℕ) [NeZero s] (hs : Squarefree s) :
    gaussSum (1 : DirichletCharacter ℂ s) ZMod.stdAddChar =
      (ArithmeticFunction.moebius s : ℂ) := by
  have hall : ∀ (s : ℕ) [NeZero s], Squarefree s →
      gaussSum (1 : DirichletCharacter ℂ s) ZMod.stdAddChar =
        (ArithmeticFunction.moebius s : ℂ) := by
    intro s
    induction s using induction_on_primes with
    | zero =>
      intro hzero
      exact (NeZero.ne 0 rfl).elim
    | one =>
      intro _ _
      simp [gaussSum, MulChar.one_apply (isUnit_of_subsingleton _)]
      exact (congrArg ZMod.stdAddChar (Subsingleton.elim _ (0 : ZMod 1))).trans
        (AddChar.map_zero_eq_one _)
    | prime_mul p a hp ih =>
      intro hpa hs
      have ha : a ≠ 0 := by
        intro ha
        apply NeZero.ne (p * a)
        rw [ha, mul_zero]
      haveI : NeZero a := ⟨ha⟩
      haveI : Fact p.Prime := ⟨hp⟩
      have hc : p.Coprime a := Nat.coprime_of_squarefree_mul hs
      rw [gaussSum_one_coprime hc, gaussSum_one_prime, ih hs.of_mul_right,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
        ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
  exact hall s hs

/-- The principal Gauss sum is the actual Möbius function at every positive
modulus. The nonsquarefree case follows from the proved conductor restriction. -/
theorem gaussSum_one_eq_moebius (s : ℕ) [NeZero s] :
    gaussSum (1 : DirichletCharacter ℂ s) ZMod.stdAddChar =
      (ArithmeticFunction.moebius s : ℂ) := by
  by_cases hs : Squarefree s
  · exact gaussSum_one_squarefree s hs
  · have hzero : gaussSum (1 : DirichletCharacter ℂ s) ZMod.stdAddChar = 0 := by
      by_contra he
      have hh := (gaussSum_ne_zero_conductor_quotient (1 : DirichletCharacter ℂ s) he).1
      exact hs (by simpa only [conductor_one, Nat.div_one] using hh)
    rw [hzero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero]

#print axioms gaussSum_changeLevel_coprime
#print axioms gaussSum_one_eq_moebius

end EllipticFirstMoment
