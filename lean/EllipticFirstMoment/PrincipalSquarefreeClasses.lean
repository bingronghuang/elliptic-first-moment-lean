import EllipticFirstMoment.PrincipalTwistConductor
import EllipticFirstMoment.SquarefreeClassCount
import EllipticFirstMoment.PositiveQuotientSquareclass

/-! # Squarefree classes in an actual primitive-output fiber

The existing squarefree decomposition has prime exponents equal to the
original exponents modulo two. The cube conductor of a fixed full
primitive output supplies these parities away from `c`. Thus the gcd
injection bounds the number of actual squarefree classes by `τ(c)`.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped Classical

theorem naturalSquarefreePart_factorization_eq_mod_two
    {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (naturalSquarefreePart n).factorization p = n.factorization p % 2 := by
  have hs := naturalSquarefreePart_squarefree n
  have hr := naturalSquareRootPart_pos hn
  have he := congrArg (fun a : ℕ => a.factorization p) (naturalSquarefreePart_mul_sq n)
  simp only [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hr.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  have hsmall := hs.natFactorization_le_one p
  omega

/-- The chosen parameters reconstruct the original integer, including
zero. No independent uniqueness assumption is required. -/
theorem naturalSquarefreeParameters_injective :
    Function.Injective (fun n : ℕ => (naturalSquarefreePart n, naturalSquareRootPart n)) := by
  intro a b hab
  have he := congrArg (fun z : ℕ × ℕ => z.1 * z.2 ^ 2) hab
  calc
    a = naturalSquarefreePart a * naturalSquareRootPart a ^ 2 :=
      (naturalSquarefreePart_mul_sq a).symm
    _ = naturalSquarefreePart b * naturalSquareRootPart b ^ 2 := he
    _ = b := naturalSquarefreePart_mul_sq b

theorem naturalSquarefreePart_image_card_le_divisors_of_parity
    {c : ℕ} (hc : 0 < c) (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 < n)
    (hparity : ∀ a ∈ S, ∀ b ∈ S, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      a.factorization p % 2 = b.factorization p % 2) :
    (S.image naturalSquarefreePart).card ≤ c.divisors.card := by
  apply squarefree_class_card_le_divisors hc (S.image naturalSquarefreePart)
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    exact naturalSquarefreePart_squarefree n
  · intro a ha b hb p hp hpc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    rw [naturalSquarefreePart_factorization_eq_mod_two (hpos n hn),
      naturalSquarefreePart_factorization_eq_mod_two (hpos r hr)]
    exact hparity n hn r hr p hp hpc

/-- The final finite-family application derives the parity profile from
the actual principal Mellin equation and the fixed dependent primitive
datum. The principal equation, integer decomposition, and output
equality are required only for members of `S`. -/
theorem principal_twisted_primitive_fiber_squarefreeClasses_card_le_divisors
    {ι : Type*} {c d : ℕ} [NeZero c] (hc2 : 2 ∣ c) (hd : d ∣ c)
    (S : Finset ι) (k q v m : ι → ℕ)
    [∀ i, NeZero (k i)] [∀ i, NeZero (m i)]
    (hq : ∀ i, q i ∣ c * (k i) ^ 2)
    (χ : ∀ i, DirichletCharacter ℂ (q i))
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c) (neg : Bool)
    (hm : ∀ i, 8 * m i ∣ c * (k i) ^ 2)
    (hmk : ∀ i ∈ S, 2 ^ v i * m i = c * k i)
    (hprincipal : ∀ i ∈ S,
      (changeLevel (Nat.dvd_lcm_left (q i) d) (χ i))⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (q i) d) ξ = 1)
    (ω : Σ f : ℕ, DirichletCharacter ℂ f)
    (hω : ∀ i ∈ S, primitiveTwistData
      (fixedReciprocityTwist (Nat.dvd_mul_right c ((k i) ^ 2))
        neg (v i) (m i) (hm i) ψ) (changeLevel (hq i) (χ i)) = ω) :
    (S.image (fun i => naturalSquarefreePart (k i))).card ≤ c.divisors.card := by
  apply squarefree_class_card_le_divisors_of_profile
    (Nat.pos_of_ne_zero (NeZero.ne c))
    (S.image (fun i => naturalSquarefreePart (k i)))
    (fun p => (ω.2 ^ 3).conductor.factorization p)
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact naturalSquarefreePart_squarefree (k i)
  · intro t ht p hp hpc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    calc
      (naturalSquarefreePart (k i)).factorization p = (k i).factorization p % 2 :=
        naturalSquarefreePart_factorization_eq_mod_two
          (Nat.pos_of_ne_zero (NeZero.ne (k i))) p
      _ = (ω.2 ^ 3).conductor.factorization p :=
        principal_twisted_primitive_data_cube_profile hc2 (hq i) hd (χ i)
          ξ ψ neg (v i) (m i) (hm i) (hmk i hi) (hprincipal i hi) ω (hω i hi) p hp hpc

#print axioms naturalSquarefreePart_factorization_eq_mod_two
#print axioms naturalSquarefreeParameters_injective
#print axioms naturalSquarefreePart_image_card_le_divisors_of_parity
#print axioms principal_twisted_primitive_fiber_squarefreeClasses_card_le_divisors

end EllipticFirstMoment
