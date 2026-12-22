import EllipticFirstMoment.DirichletConductor
import EllipticFirstMoment.CRTFourier

/-! # Actual CRT factors of arbitrary Dirichlet characters -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n]

noncomputable def crtLeftChar (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ m where
  toFun x := χ ((ZMod.chineseRemainder hc).symm (x, 1))
  map_one' := by
    change χ ((ZMod.chineseRemainder hc).symm 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, one_mul]
  map_nonunit' x hx := by
    apply MulChar.map_nonunit
    intro he
    apply hx
    simpa only [reduceLeft_chineseRemainder_symm] using he.map (reduceLeft (m := m) (n := n))

noncomputable def crtRightChar (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ n where
  toFun x := χ ((ZMod.chineseRemainder hc).symm (1, x))
  map_one' := by
    change χ ((ZMod.chineseRemainder hc).symm 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, one_mul]
  map_nonunit' x hx := by
    apply MulChar.map_nonunit
    intro he
    apply hx
    simpa only [reduceRight_chineseRemainder_symm] using he.map (reduceRight (m := m) (n := n))

theorem dirichletChar_crt (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) (x : ZMod (m * n)) :
    χ x = crtLeftChar hc χ (reduceLeft x) * crtRightChar hc χ (reduceRight x) := by
  change χ x = χ ((ZMod.chineseRemainder hc).symm (reduceLeft x, 1)) *
    χ ((ZMod.chineseRemainder hc).symm (1, reduceRight x))
  rw [← map_mul, ← map_mul]
  congr 1
  apply (ZMod.chineseRemainder hc).injective
  simp only [RingEquiv.apply_symm_apply, Prod.mk_mul_mk, mul_one, one_mul]
  exact Prod.ext (chineseRemainder_fst hc x) (chineseRemainder_snd hc x)

theorem dirichlet_gaussSum_crt (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) :
    gaussSum χ ZMod.stdAddChar =
      gaussSum (crtLeftChar hc χ) (ZMod.stdAddChar.mulShift (n : ZMod m)⁻¹) *
        gaussSum (crtRightChar hc χ) (ZMod.stdAddChar.mulShift (m : ZMod n)⁻¹) := by
  unfold gaussSum
  rw [sum_chineseRemainder hc]
  simp only [dirichletChar_crt hc, stdAddChar_crt hc,
    reduceLeft_chineseRemainder_symm, reduceRight_chineseRemainder_symm,
    AddChar.mulShift_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem dirichletChar_crt_changeLevel (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) :
    χ = changeLevel (Nat.dvd_mul_right m n) (crtLeftChar hc χ) *
      changeLevel (Nat.dvd_mul_left n m) (crtRightChar hc χ) := by
  apply MulChar.ext
  intro x
  simp only [MulChar.mul_apply, changeLevel_eq_cast_of_dvd]
  exact dirichletChar_crt hc χ x

theorem conductor_mul_eq_mul_of_coprime {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hc : χ.conductor.Coprime ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm
  · exact (conductor_mul_dvd_lcm_conductor χ ψ).trans
      (Nat.lcm_dvd_mul _ _)
  · apply hc.mul_dvd_of_dvd_of_dvd
    · exact hc.dvd_of_dvd_mul_right
        ((conductor_dvd_lcm_twist χ ψ).trans (Nat.lcm_dvd_mul _ _))
    · have he : ψ.conductor ∣ (χ * ψ).conductor * χ.conductor := by
        simpa only [mul_comm] using
          (conductor_dvd_lcm_twist ψ χ).trans (Nat.lcm_dvd_mul _ _)
      exact hc.symm.dvd_of_dvd_mul_right he

/-- The conductor itself factors under CRT; this permits the prime-power
Gauss restriction to be transferred back to the original modulus. -/
theorem dirichlet_conductor_crt (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) :
    χ.conductor = (crtLeftChar hc χ).conductor * (crtRightChar hc χ).conductor := by
  have hd : (crtLeftChar hc χ).conductor.Coprime (crtRightChar hc χ).conductor :=
    hc.of_dvd (crtLeftChar hc χ).conductor_dvd_level
      (crtRightChar hc χ).conductor_dvd_level
  have he := conductor_mul_eq_mul_of_coprime
    (changeLevel (Nat.dvd_mul_right m n) (crtLeftChar hc χ))
    (changeLevel (Nat.dvd_mul_left n m) (crtRightChar hc χ))
    (by simpa only [conductor_changeLevel] using hd)
  rw [← dirichletChar_crt_changeLevel hc χ] at he
  simpa only [conductor_changeLevel] using he

#print axioms dirichletChar_crt
#print axioms dirichlet_gaussSum_crt
#print axioms dirichlet_conductor_crt

end EllipticFirstMoment
