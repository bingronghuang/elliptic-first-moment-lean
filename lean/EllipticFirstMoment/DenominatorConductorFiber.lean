import EllipticFirstMoment.CommonCharacterCoefficients

/-!
# Uniqueness in the actual denominator and primitive-character fiber

For `q = c*k^2/g`, lift the original character to `c*k^2`, apply the known
twist, and take its actual primitive character. Once the ratio parameters
are fixed, the resulting data determines both `k` and the original character.
The separate theorem bounding the allowable ratio parameters remains a
distinct input to the manuscript's final multiplicity estimate.
-/

namespace EllipticFirstMoment

open DirichletCharacter

noncomputable def denominatorPrimitiveData (c g : ℕ)
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (k : ℕ) (hk : g ∣ c * k ^ 2) (χ : DirichletCharacter ℂ (c * k ^ 2 / g)) :
    Σ f : ℕ, DirichletCharacter ℂ f :=
  primitiveTwistData (ψ k) (changeLevel (Nat.div_dvd_of_dvd hk) χ)

/-- The positive denominator parameter is uniquely determined by `c*k²/g`. -/
theorem denominator_parameter_unique (c g k₁ k₂ : ℕ) (hc : 0 < c)
    (h₁ : g ∣ c * k₁ ^ 2) (h₂ : g ∣ c * k₂ ^ 2)
    (he : c * k₁ ^ 2 / g = c * k₂ ^ 2 / g) : k₁ = k₂ := by
  have hs : c * k₁ ^ 2 = c * k₂ ^ 2 := by
    rw [← Nat.div_mul_cancel h₁, ← Nat.div_mul_cancel h₂, he]
  have hp : k₁ ^ 2 = k₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hc hs
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hp

/-- This is the uniqueness assertion after `lf:conductor-fiber`, including
the change of level before twisting. Equality of the primitive data and
fixed `f*b=q*a` imply equality in the dependent family of original characters. -/
theorem denominator_conductor_fiber_unique (c g a b : ℕ)
    (hc : 0 < c) (ha : 0 < a)
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (h₁ : g ∣ c * k₁ ^ 2) (h₂ : g ∣ c * k₂ ^ 2)
    (χ₁ : DirichletCharacter ℂ (c * k₁ ^ 2 / g))
    (χ₂ : DirichletCharacter ℂ (c * k₂ ^ 2 / g))
    (hf₁ : (denominatorPrimitiveData c g ψ k₁ h₁ χ₁).1 * b = (c * k₁ ^ 2 / g) * a)
    (hf₂ : (denominatorPrimitiveData c g ψ k₂ h₂ χ₂).1 * b = (c * k₂ ^ 2 / g) * a)
    (he : denominatorPrimitiveData c g ψ k₁ h₁ χ₁ =
      denominatorPrimitiveData c g ψ k₂ h₂ χ₂) :
    (⟨k₁, χ₁⟩ : Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)) = ⟨k₂, χ₂⟩ := by
  have hf := congrArg Sigma.fst he
  have hq : c * k₁ ^ 2 / g = c * k₂ ^ 2 / g := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [← hf₁, ← hf₂, hf]
  have hk := denominator_parameter_unique c g k₁ k₂ hc h₁ h₂ hq
  subst k₂
  haveI : NeZero (c * k₁ ^ 2) := ⟨Nat.mul_ne_zero hc.ne' (pow_ne_zero 2 hk₁.ne')⟩
  have hχ : χ₁ = χ₂ := by
    apply changeLevel_injective (Nat.div_dvd_of_dvd h₁)
    exact primitiveTwistData_injective (ψ k₁) he
  exact congrArg (Sigma.mk k₁) hχ

#print axioms denominator_conductor_fiber_unique

end EllipticFirstMoment
