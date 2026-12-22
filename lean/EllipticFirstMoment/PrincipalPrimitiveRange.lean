import EllipticFirstMoment.PrincipalGaussWeightedFiber
import EllipticFirstMoment.PrincipalReciprocitySupport

/-! # Actual primitive-output range for nonzero principal Gauss weights

Nonzero weight implies a nonzero original Gauss sum. The proved support
then gives `f | c rad(k)`, and the actual upper endpoint `k ≤ 2K` gives
`f ≤ 2cK`. The finite image statement removes exactly the zero-weight
terms, whose removal preserves every real weighted sum.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem principalGaussFamilyPrimitiveData_conductor_dvd
    {c d : ℕ} [NeZero c] (hc16 : 16 ∣ c) (hc3 : 3 ∣ c) (hd : d ∣ c)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
    (x : PrincipalGaussFamilyDatum c)
    (hmk : 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ))
    (hprincipal :
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1)
    (hweight : principalGaussFamilyWeight x ≠ 0) :
    (principalGaussFamilyPrimitiveData neg v m hm ψ x).1 ∣
      c * ∏ p ∈ (x.1 : ℕ).primeFactors, p := by
  haveI : NeZero (c * (x.1 : ℕ) ^ 2 / x.2.1.val) :=
    ⟨(divisorQuotient_pos x.2.1).ne'⟩
  have hτ : gaussSum x.2.2 ZMod.stdAddChar ≠ 0 := by
    intro hz
    apply hweight
    dsimp only [principalGaussFamilyWeight, divisorGaussWeight]
    rw [hz, norm_zero, zero_div]
  change (denominatorTwistedCharacter
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1)
    x.2.2 neg (v x.1) (m x.1) (hm x.1) ψ).conductor ∣ _
  exact principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical
    (Nat.pos_of_ne_zero (NeZero.ne c)) x.1.pos hc16 hc3
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1) hd x.2.2 ξ
    hprincipal hτ neg (v x.1) (m x.1) (hm x.1) hmk ψ

/-- This is the sharp linear conductor range needed in the ordinary
primitive large sieve for principal residues. -/
theorem principalGaussFamilyPrimitiveData_range
    {c d : ℕ} [NeZero c] (hc16 : 16 ∣ c) (hc3 : 3 ∣ c) (hd : d ∣ c)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
    (x : PrincipalGaussFamilyDatum c)
    (hmk : 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ))
    (hprincipal :
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1)
    (hweight : principalGaussFamilyWeight x ≠ 0)
    (K : ℝ) (hupper : ((x.1 : ℕ) : ℝ) ≤ 2 * K) :
    let Δ := principalGaussFamilyPrimitiveData neg v m hm ψ x
    0 < Δ.1 ∧ (Δ.1 : ℝ) ≤ 2 * (c : ℝ) * K ∧ Δ.2.IsPrimitive := by
  let θ := denominatorTwistedCharacter
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1)
    x.2.2 neg (v x.1) (m x.1) (hm x.1) ψ
  change 0 < θ.conductor ∧ (θ.conductor : ℝ) ≤ 2 * (c : ℝ) * K ∧
    θ.primitiveCharacter.IsPrimitive
  refine ⟨Nat.pos_of_ne_zero θ.conductor_ne_zero, ?_, θ.primitiveCharacter_isPrimitive⟩
  have hs : θ.conductor ∣ c * ∏ p ∈ (x.1 : ℕ).primeFactors, p :=
    principalGaussFamilyPrimitiveData_conductor_dvd hc16 hc3 hd ξ ψ neg v m hm x
      hmk hprincipal hweight
  have hradpos : 0 < ∏ p ∈ (x.1 : ℕ).primeFactors, p :=
    Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors (x.1 : ℕ)).ne_zero
  have hradle : (∏ p ∈ (x.1 : ℕ).primeFactors, p) ≤ (x.1 : ℕ) :=
    Nat.le_of_dvd x.1.pos (x.1 : ℕ).prod_primeFactors_dvd
  have hnat : θ.conductor ≤ c * (x.1 : ℕ) :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne c)) hradpos) hs).trans
      (Nat.mul_le_mul_left c hradle)
  have hreal : (θ.conductor : ℝ) ≤ (c : ℝ) * ((x.1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    _ ≤ (c : ℝ) * ((x.1 : ℕ) : ℝ) := hreal
    _ ≤ (c : ℝ) * (2 * K) := mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg c)
    _ = _ := by ring

/-- Deleting zero weights preserves every weighted real sum, including
the absolute moments used in the later Cauchy step. -/
theorem principalGaussFamily_nonzero_filter_sum
    {c : ℕ} [NeZero c] (S : Finset (PrincipalGaussFamilyDatum c))
    (b : PrincipalGaussFamilyDatum c → ℝ) :
    (∑ x ∈ S.filter (fun x => principalGaussFamilyWeight x ≠ 0),
      principalGaussFamilyWeight x * b x) =
      ∑ x ∈ S, principalGaussFamilyWeight x * b x := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  have hz : principalGaussFamilyWeight x = 0 := by
    simpa only [Finset.mem_filter, hx, true_and, not_not] using hnot
  rw [hz, zero_mul]

theorem principalGaussFamilyPrimitiveData_nonzero_image_range
    {c d : ℕ} [NeZero c] (hc16 : 16 ∣ c) (hc3 : 3 ∣ c) (hd : d ∣ c)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
    (K : ℝ) (S : Finset (PrincipalGaussFamilyDatum c))
    (hmk : ∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ))
    (hprincipal : ∀ x ∈ S,
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1)
    (hupper : ∀ x ∈ S, ((x.1 : ℕ) : ℝ) ≤ 2 * K) :
    ∀ Δ ∈ (S.filter (fun x => principalGaussFamilyWeight x ≠ 0)).image
      (principalGaussFamilyPrimitiveData neg v m hm ψ),
      0 < Δ.1 ∧ (Δ.1 : ℝ) ≤ 2 * (c : ℝ) * K ∧ Δ.2.IsPrimitive := by
  intro Δ hΔ
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hΔ
  obtain ⟨hxS, hxw⟩ := Finset.mem_filter.mp hx
  exact principalGaussFamilyPrimitiveData_range hc16 hc3 hd ξ ψ neg v m hm x
    (hmk x hxS) (hprincipal x hxS) hxw K (hupper x hxS)

#print axioms principalGaussFamilyPrimitiveData_conductor_dvd
#print axioms principalGaussFamilyPrimitiveData_range
#print axioms principalGaussFamily_nonzero_filter_sum
#print axioms principalGaussFamilyPrimitiveData_nonzero_image_range

end EllipticFirstMoment
