import EllipticFirstMoment.PrincipalCharacterRelation
import EllipticFirstMoment.ActualConductorFiber

set_option autoImplicit false

/-! # Primitive cubic conductors in the actual principal-character fiber

The fixed-period character is lifted from `c`, and the reciprocity data
satisfies the genuine decomposition `2^v m = c k`. Away from `c`, the
cube of the actual primitive output character has conductor exponent
`v_p(k) mod 2`. Fixing the entire primitive datum therefore fixes these
parities. No inference is made from the conductor of the output alone.

Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter

theorem factorization_eq_of_twoPower_decomposition_outside
    {c k m : ℕ} [NeZero c] [NeZero k] [NeZero m]
    (v : ℕ) (hmk : 2 ^ v * m = c * k)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) :
    m.factorization p = k.factorization p := by
  have hpnot2 : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    have hge := hp.two_le
    omega
  have hpnotpow : ¬ p ∣ 2 ^ v := fun h => hpnot2 (hp.dvd_of_dvd_pow h)
  have he := congrArg (fun n : ℕ => n.factorization p) hmk
  simpa only [Nat.factorization_mul (pow_ne_zero v (by decide : (2 : ℕ) ≠ 0))
      (NeZero.ne m), Nat.factorization_mul (NeZero.ne c) (NeZero.ne k),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpnotpow,
    Nat.factorization_eq_zero_of_not_dvd hpc, zero_add] using he

set_option maxHeartbeats 800000 in
/-- The conductor belongs to the cube of the actual primitive output.
The principal condition at `lcm(q,d)` and both fixed-period factors are
used explicitly before applying the exact reciprocity conductor. -/
theorem principal_twisted_primitive_cube_conductor_factorization
    {c k q d : ℕ} [NeZero c] [NeZero k]
    (hc2 : 2 ∣ c) (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (ψ : DirichletCharacter ℂ c) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (hmk : 2 ^ v * m = c * k)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
    (θ.primitiveCharacter ^ 3).conductor.factorization p = k.factorization p % 2 := by
  let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
  change (θ.primitiveCharacter ^ 3).conductor.factorization p = _
  let hcQ : c ∣ c * k ^ 2 := Nat.dvd_mul_right c (k ^ 2)
  have hℓ : q.lcm d ∣ c * k ^ 2 := Nat.lcm_dvd hq (hd.trans hcQ)
  let A : DirichletCharacter ℂ (c * k ^ 2) :=
    changeLevel (hd.trans hcQ) ξ * (changeLevel hcQ ψ) ^ 3
  let B : DirichletCharacter ℂ (c * k ^ 2) :=
    changeLevel hm (signedReciprocityCharacter neg v m)
  have hEq := principal_reciprocity_primitive_cube_eq
    (Nat.dvd_lcm_left q d) (Nat.dvd_lcm_right q d) hℓ χ ξ
    (changeLevel hcQ ψ) neg v m hm hprincipal
  have hθ : changeLevel θ.conductor_dvd_level (θ.primitiveCharacter ^ 3) = A * B := by
    rw [map_pow, changeLevel_primitiveCharacter]
    simp only [map_pow, changeLevel_primitiveCharacter] at hEq
    simpa only [θ, denominatorTwistedCharacter, fixedReciprocityTwist,
      A, B, mul_assoc] using hEq
  have hA : A.conductor ∣ c := by
    dsimp only [A]
    apply (conductor_mul_dvd_lcm_conductor _ _).trans
    apply Nat.lcm_dvd
    · rw [conductor_changeLevel]
      exact ξ.conductor_dvd_level.trans hd
    · apply (conductor_pow_dvd _ 3).trans
      rw [conductor_changeLevel]
      exact ψ.conductor_dvd_level
  have hA0 : A.conductor.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hpc (h.trans hA))
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact hpc hc2
  have hB : (A * B).conductor.factorization p = m.factorization p % 2 := by
    rw [mul_comm A B, conductor_twist_factorization_eq_of_eq_zero B A p hA0]
    dsimp only [B]
    rw [conductor_changeLevel]
    exact signedReciprocityCharacter_conductor_factorization_eq_mod_two neg v m p hp hp2
  have hcond := congrArg
    (fun ρ : DirichletCharacter ℂ (c * k ^ 2) => ρ.conductor.factorization p) hθ
  simp only [conductor_changeLevel] at hcond
  exact hcond.trans (hB.trans (congrArg (fun n : ℕ => n % 2)
    (factorization_eq_of_twoPower_decomposition_outside v hmk p hp hp2 hpc)))

/-- Transporting through the full dependent primitive datum is safe:
the character, its displayed primitive level, and its cube are all
transported together. Fixing only the conductor would not imply this. -/
theorem principal_twisted_primitive_data_cube_profile
    {c k q d : ℕ} [NeZero c] [NeZero k]
    (hc2 : 2 ∣ c) (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (ψ : DirichletCharacter ℂ c) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (hmk : 2 ^ v * m = c * k)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (ω : Σ f : ℕ, DirichletCharacter ℂ f)
    (hω : primitiveTwistData
      (fixedReciprocityTwist (Nat.dvd_mul_right c (k ^ 2)) neg v m hm ψ)
      (changeLevel hq χ) = ω)
    (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    k.factorization p % 2 = (ω.2 ^ 3).conductor.factorization p := by
  have hcube := principal_twisted_primitive_cube_conductor_factorization
    hc2 hq hd χ ξ ψ neg v m hm hmk hprincipal p hp hpc
  have he := congrArg
    (fun Δ : Σ f : ℕ, DirichletCharacter ℂ f => (Δ.2 ^ 3).conductor.factorization p) hω
  exact hcube.symm.trans he

/-- In a family with fixed full primitive output, all denominator
indices have the same prime-exponent parity away from the fixed period.
The family may be the subtype of any actual finite output fiber. -/
theorem principal_twisted_primitive_fiber_parity_eq
    {ι : Type*} {c d : ℕ} [NeZero c] (hc2 : 2 ∣ c) (hd : d ∣ c)
    (k q v m : ι → ℕ) [∀ i, NeZero (k i)] [∀ i, NeZero (m i)]
    (hq : ∀ i, q i ∣ c * (k i) ^ 2)
    (χ : ∀ i, DirichletCharacter ℂ (q i))
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c) (neg : Bool)
    (hm : ∀ i, 8 * m i ∣ c * (k i) ^ 2)
    (hmk : ∀ i, 2 ^ v i * m i = c * k i)
    (hprincipal : ∀ i,
      (changeLevel (Nat.dvd_lcm_left (q i) d) (χ i))⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (q i) d) ξ = 1)
    (ω : Σ f : ℕ, DirichletCharacter ℂ f)
    (hω : ∀ i, primitiveTwistData
      (fixedReciprocityTwist (Nat.dvd_mul_right c ((k i) ^ 2))
        neg (v i) (m i) (hm i) ψ) (changeLevel (hq i) (χ i)) = ω)
    (i j : ι) (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    (k i).factorization p % 2 = (k j).factorization p % 2 := by
  have hi := principal_twisted_primitive_data_cube_profile hc2 (hq i) hd (χ i)
    ξ ψ neg (v i) (m i) (hm i) (hmk i) (hprincipal i) ω (hω i) p hp hpc
  have hj := principal_twisted_primitive_data_cube_profile hc2 (hq j) hd (χ j)
    ξ ψ neg (v j) (m j) (hm j) (hmk j) (hprincipal j) ω (hω j) p hp hpc
  exact hi.trans hj.symm

#print axioms factorization_eq_of_twoPower_decomposition_outside
#print axioms principal_twisted_primitive_cube_conductor_factorization
#print axioms principal_twisted_primitive_data_cube_profile
#print axioms principal_twisted_primitive_fiber_parity_eq

end EllipticFirstMoment
