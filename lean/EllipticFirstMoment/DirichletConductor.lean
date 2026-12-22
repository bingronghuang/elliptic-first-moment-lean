import EllipticFirstMoment.CharacterMoment
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Actual conductor comparison under a fixed character twist

These are arithmetic inputs to `lf:conductor-fiber`. Both conductors are the
mathlib conductors of actual Dirichlet characters. No final conductor-ratio
condition is assumed.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- Recovering the original character by the inverse twist gives the reverse
conductor divisibility, complementing mathlib's forward divisibility. -/
theorem conductor_dvd_lcm_twist (χ ψ : DirichletCharacter ℂ q) :
    χ.conductor ∣ (χ * ψ).conductor.lcm ψ.conductor := by
  have he := conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  simpa only [mul_inv_cancel_right, conductor_inv] using he

theorem conductor_twist_factorization_le (χ ψ : DirichletCharacter ℂ q) (p : ℕ) :
    (χ * ψ).conductor.factorization p ≤
      max (χ.conductor.factorization p) (ψ.conductor.factorization p) := by
  have hd := (Nat.factorization_le_iff_dvd (χ * ψ).conductor_ne_zero
    (Nat.lcm_ne_zero χ.conductor_ne_zero ψ.conductor_ne_zero)).mpr
      (conductor_mul_dvd_lcm_conductor χ ψ)
  simpa only [Nat.factorization_lcm χ.conductor_ne_zero ψ.conductor_ne_zero,
    Finsupp.sup_apply] using hd p

theorem conductor_factorization_le_twist (χ ψ : DirichletCharacter ℂ q) (p : ℕ) :
    χ.conductor.factorization p ≤
      max ((χ * ψ).conductor.factorization p) (ψ.conductor.factorization p) := by
  have hd := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero
    (Nat.lcm_ne_zero (χ * ψ).conductor_ne_zero ψ.conductor_ne_zero)).mpr
      (conductor_dvd_lcm_twist χ ψ)
  simpa only [Nat.factorization_lcm (χ * ψ).conductor_ne_zero ψ.conductor_ne_zero,
    Finsupp.sup_apply] using hd p

/-- If the original conductor exponent is larger than that of the twist,
the exponent is preserved exactly. -/
theorem conductor_twist_factorization_eq_of_lt (χ ψ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : ψ.conductor.factorization p < χ.conductor.factorization p) :
    (χ * ψ).conductor.factorization p = χ.conductor.factorization p := by
  have h₁ := conductor_twist_factorization_le χ ψ p
  have h₂ := conductor_factorization_le_twist χ ψ p
  omega

/-- The specific tame-twist comparison used at exponents at least two. -/
theorem conductor_twist_preserves_high_exponent (χ ψ : DirichletCharacter ℂ q)
    (p : ℕ) (hχ : 2 ≤ χ.conductor.factorization p)
    (hψ : ψ.conductor.factorization p ≤ 1) :
    (χ * ψ).conductor.factorization p = χ.conductor.factorization p :=
  conductor_twist_factorization_eq_of_lt χ ψ p (by omega)

theorem conductor_twist_tame_exponent_le_one (χ ψ : DirichletCharacter ℂ q)
    (p : ℕ) (hχ : χ.conductor.factorization p ≤ 1)
    (hψ : ψ.conductor.factorization p ≤ 1) :
    (χ * ψ).conductor.factorization p ≤ 1 := by
  have he := conductor_twist_factorization_le χ ψ p
  omega

/-- Retain both the actual primitive conductor and the primitive character. -/
noncomputable def primitiveTwistData (ψ χ : DirichletCharacter ℂ q) :
    Σ f : ℕ, DirichletCharacter ℂ f :=
  ⟨(χ * ψ).conductor, (χ * ψ).primitiveCharacter⟩

/-- For a known level and known twist, a resulting primitive character
determines the original character uniquely. -/
theorem primitiveTwistData_injective (ψ : DirichletCharacter ℂ q) :
    Function.Injective (primitiveTwistData ψ) := by
  intro χ₁ χ₂ h
  let decode (s : Σ f : ℕ, DirichletCharacter ℂ f) : DirichletCharacter ℂ q :=
    if hd : s.1 ∣ q then changeLevel hd s.2 else 1
  have he := congrArg decode h
  have he' : χ₁ * ψ = χ₂ * ψ := by
    simpa only [decode, primitiveTwistData,
      dite_eq_left (χ₁ * ψ).conductor_dvd_level,
      dite_eq_left (χ₂ * ψ).conductor_dvd_level, changeLevel_primitiveCharacter] using he
  exact mul_right_cancel he'

theorem primitiveTwistData_fiber_card_le_one (ψ : DirichletCharacter ℂ q)
    (s : Finset (DirichletCharacter ℂ q)) (ω : Σ f : ℕ, DirichletCharacter ℂ f) :
    (s.filter fun χ => primitiveTwistData ψ χ = ω).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro χ₁ h₁ χ₂ h₂
  exact primitiveTwistData_injective ψ
    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)

#print axioms conductor_twist_preserves_high_exponent
#print axioms conductor_twist_tame_exponent_le_one
#print axioms primitiveTwistData_injective
#print axioms primitiveTwistData_fiber_card_le_one

end EllipticFirstMoment
