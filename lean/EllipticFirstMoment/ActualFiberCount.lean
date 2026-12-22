import EllipticFirstMoment.TwistedCharacterSupport
import EllipticFirstMoment.ConductorFiberGrowth
import EllipticFirstMoment.DenominatorConductorFiber

/-! # Counting the actual primitive-character fibers

The only support restrictions are positivity of the denominator parameter,
integrality of `c*k²/g`, and nonvanishing of its original Gauss sum. The
conductor ratio and its bounded set of divisors are proved, not assumed.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

noncomputable def denominatorReciprocityTwists (c : ℕ) (neg : Bool)
    (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (k : ℕ) : DirichletCharacter ℂ (c * k ^ 2) :=
  fixedReciprocityTwist (Nat.dvd_mul_right c (k ^ 2)) neg (v k) (m k) (hm k) ξ

/-- An arbitrary finite subset of one actual primitive-data fiber has at
most one member for each of the proved allowable divisor pairs. -/
theorem actual_conductor_fiber_card
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (d : Σ f : ℕ, DirichletCharacter ℂ f)
    (hdata : ∀ x (hx : x ∈ s),
      denominatorPrimitiveData c g (denominatorReciprocityTwists c neg v m hm ξ)
        x.1 (hdiv x hx) x.2 = d) :
    s.card ≤ ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card) ^ 2 := by
  let M := (2 ^ 8 * 3 ^ 8) * ∏ p ∈ (c * g).primeFactors, p
  let ψ := denominatorReciprocityTwists c neg v m hm ξ
  have hM : M ≠ 0 := Nat.mul_ne_zero (by decide)
    (Nat.squarefree_prod_primeFactors (c * g)).ne_zero
  have H (x : s) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ M ∧ b ∣ M ∧
      (denominatorPrimitiveData c g ψ x.1.1 (hdiv x.1 x.2) x.1.2).1 * b =
        (c * x.1.1 ^ 2 / g) * a := by
    haveI : NeZero x.1.1 := ⟨(hpos x.1 x.2).ne'⟩
    have hQ : 0 < c * x.1.1 ^ 2 := Nat.mul_pos
      (Nat.pos_of_ne_zero (NeZero.ne c)) (pow_pos (hpos x.1 x.2) _)
    haveI : NeZero (c * x.1.1 ^ 2 / g) := ⟨(Nat.div_pos
      (Nat.le_of_dvd hQ (hdiv x.1 x.2))
      (Nat.pos_of_ne_zero (NeZero.ne g))).ne'⟩
    simpa only [M, ψ, denominatorPrimitiveData, primitiveTwistData,
      denominatorTwistedCharacter, denominatorReciprocityTwists] using
      actual_conductor_fiber_ratio hc hs (Nat.div_mul_cancel (hdiv x.1 x.2))
        (Nat.div_dvd_of_dvd (hdiv x.1 x.2)) x.1.2 (hgauss x.1 x.2)
        neg (v x.1.1) (m x.1.1) (hm x.1.1) ξ
  choose a b ha hb had hbd he using H
  let F : s → (M.divisors ×ˢ M.divisors) := fun x =>
    ⟨(a x, b x), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨had x, hM⟩, Nat.mem_divisors.mpr ⟨hbd x, hM⟩⟩⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    have hab : (a x, b x) = (a y, b y) := congrArg Subtype.val hxy
    have hea : a x = a y := congrArg Prod.fst hab
    have heb : b x = b y := congrArg Prod.snd hab
    apply Subtype.ext
    apply denominator_conductor_fiber_unique c g (a x) (b x)
      (Nat.pos_of_ne_zero (NeZero.ne c)) (ha x) ψ
      x.1.1 y.1.1 (hpos x.1 x.2) (hdiv x.1 x.2) (hdiv y.1 y.2)
      x.1.2 y.1.2 (he x)
    · simpa only [hea, heb] using he y
    · exact (hdata x.1 x.2).trans (hdata y.1 y.2).symm
  have hcF := Finset.card_le_card_of_injective hinj
  simpa only [Finset.card_product, ← pow_two, M] using hcF

/-- Include the complete common-coefficient family in the exact fiber count. -/
theorem actual_conductor_fiber_masks_card
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (d : Σ f : ℕ, DirichletCharacter ℂ f)
    (hdata : ∀ x (hx : x ∈ s),
      denominatorPrimitiveData c g (denominatorReciprocityTwists c neg v m hm ξ)
        x.1 (hdiv x hx) x.2 = d) :
    s.card * (c * g).primeFactors.powerset.card ≤
      (((2 ^ 8 * 3 ^ 8) * (c * g)).divisors.card) ^ 3 := by
  exact (Nat.mul_le_mul_right _
    (actual_conductor_fiber_card hc hs neg v m hm ξ s hpos hdiv hgauss d hdata)).trans
    (conductor_ratio_masks_count_le (by decide)
      (Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne g)))

section Uniform

attribute [local irreducible] Nat.primeFactors Nat.divisors

/-- All arithmetic parameters and finite families are quantified after the
constant. This includes the complete family of common coefficient masks. -/
theorem actual_conductor_fiber_masks_uniform {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (c c₁ g : ℕ) [NeZero c] [NeZero g]
        (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
        (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
        (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
        (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
        (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0)
        (d : Σ f : ℕ, DirichletCharacter ℂ f)
        (hdata : ∀ x (hx : x ∈ s),
          denominatorPrimitiveData c g (denominatorReciprocityTwists c neg v m hm ξ)
            x.1 (hdiv x hx) x.2 = d),
        (s.card : ℝ) * (c * g).primeFactors.powerset.card ≤ A * ((c * g : ℕ) : ℝ) ^ η := by
  obtain ⟨A, hA, hb⟩ := conductor_ratio_masks_subpolynomial (2 ^ 8 * 3 ^ 8) (by decide) hη
  refine ⟨A, hA, ?_⟩
  intro c c₁ g hc0 hg0 hc hs neg v m hm0 hm ξ s hpos hdiv hgauss d hdata
  have hcount := Nat.mul_le_mul_right ((c * g).primeFactors.powerset.card)
    (actual_conductor_fiber_card hc hs neg v m hm ξ s hpos hdiv hgauss d hdata)
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcount
  have hanalytic := hb (c * g) (Nat.mul_pos
    (Nat.pos_of_ne_zero (NeZero.ne c)) (Nat.pos_of_ne_zero (NeZero.ne g)))
  simpa only [Nat.cast_mul] using hcast.trans hanalytic

end Uniform

#print axioms actual_conductor_fiber_card
#print axioms actual_conductor_fiber_masks_card
#print axioms actual_conductor_fiber_masks_uniform

end EllipticFirstMoment

