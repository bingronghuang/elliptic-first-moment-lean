import EllipticFirstMoment.ReciprocityConductorExact

/-! The character equation forced by a principal Mellin residue.
All equalities are in genuine Dirichlet character groups. In particular,
the principal character retains its zero values at nonunits. The common
level and the primitive character are not replaced by pointwise aliases.
Draft pending compilation. -/

namespace EllipticFirstMoment

open DirichletCharacter

theorem cube_eq_of_inverse_cube_twist_eq_one {G : Type*} [CommGroup G]
    (χ ξ : G) (h : χ⁻¹ ^ 3 * ξ = 1) : χ ^ 3 = ξ := by
  have he := congrArg (fun x : G => χ ^ 3 * x) h
  simpa only [← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul, mul_one] using he.symm

theorem principal_twist_cube_eq {Q : ℕ} [NeZero Q]
    (χ ξ ψ κ : DirichletCharacter ℂ Q)
    (hprincipal : χ⁻¹ ^ 3 * ξ = 1) (hκ : κ ^ 2 = 1) :
    (χ * ψ * κ) ^ 3 = (ξ * ψ ^ 3) * κ := by
  have hcube : χ ^ 3 = ξ := cube_eq_of_inverse_cube_twist_eq_one χ ξ hprincipal
  have hκcube : κ ^ 3 = κ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hκ, pow_one, one_mul]
  rw [mul_pow, mul_pow, hcube, hκcube]

/-- Passing to the primitive character preserves the exact equation after
raising it back to the displayed denominator level. -/
theorem principal_primitive_twist_cube_eq {Q : ℕ} [NeZero Q]
    (χ ξ ψ κ : DirichletCharacter ℂ Q)
    (hprincipal : χ⁻¹ ^ 3 * ξ = 1) (hκ : κ ^ 2 = 1) :
    changeLevel (χ * ψ * κ).conductor_dvd_level
      ((χ * ψ * κ).primitiveCharacter ^ 3) = (ξ * ψ ^ 3) * κ := by
  rw [map_pow, changeLevel_primitiveCharacter]
  exact principal_twist_cube_eq χ ξ ψ κ hprincipal hκ

/-- The principal condition is first imposed at `lcm(q,d)`. Its lift to
Q is proved by the actual `changeLevel` homomorphism. -/
theorem principal_condition_changeLevel {q d ℓ Q : ℕ}
    (hq : q ∣ ℓ) (hd : d ∣ ℓ) (hℓ : ℓ ∣ Q)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel hq χ)⁻¹ ^ 3 * changeLevel hd ξ = 1) :
    (changeLevel (hq.trans hℓ) χ)⁻¹ ^ 3 * changeLevel (hd.trans hℓ) ξ = 1 := by
  have he := congrArg (changeLevel hℓ) hprincipal
  simpa only [map_mul, map_pow, map_inv, map_one, ← changeLevel_trans] using he

/-- The residue identity for the actual signed quadratic-reciprocity
character. The hypothesis is exactly that the first L-function is
principal; no conductor or weighted-fiber conclusion is assumed. -/
theorem principal_reciprocity_primitive_cube_eq
    {q d ℓ Q : ℕ} [NeZero Q] (hq : q ∣ ℓ) (hd : d ∣ ℓ) (hℓ : ℓ ∣ Q)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (ψ : DirichletCharacter ℂ Q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ Q)
    (hprincipal : (changeLevel hq χ)⁻¹ ^ 3 * changeLevel hd ξ = 1) :
    let θ := changeLevel (hq.trans hℓ) χ * ψ *
      changeLevel hm (signedReciprocityCharacter neg v m)
    changeLevel θ.conductor_dvd_level (θ.primitiveCharacter ^ 3) =
      (changeLevel (hd.trans hℓ) ξ * ψ ^ 3) *
        changeLevel hm (signedReciprocityCharacter neg v m) := by
  apply principal_primitive_twist_cube_eq
  · exact principal_condition_changeLevel hq hd hℓ χ ξ hprincipal
  · rw [← map_pow, signedReciprocityCharacter_sq_eq_one, map_one]

#print axioms cube_eq_of_inverse_cube_twist_eq_one
#print axioms principal_twist_cube_eq
#print axioms principal_primitive_twist_cube_eq
#print axioms principal_condition_changeLevel
#print axioms principal_reciprocity_primitive_cube_eq

end EllipticFirstMoment
