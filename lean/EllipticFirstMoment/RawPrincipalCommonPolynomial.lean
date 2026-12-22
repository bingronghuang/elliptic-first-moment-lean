import EllipticFirstMoment.PrincipalCoprimeLargeSieve
import EllipticFirstMoment.ReciprocityDenominator
import EllipticFirstMoment.RawNonprincipalCommonCoefficients

set_option autoImplicit false

/-!
# The actual common polynomial in the principal residue family

For every positive integer frequency, choose its genuine odd-part
decomposition of c*n once, independently of every coefficient and finite
family. The original signed Jacobi factor becomes the corresponding
reciprocity character. Together with psi and chi it is exactly the
displayed character at Q=c*n^2 used by PrincipalCoprimeLargeSieve.

The original Q-coprimality filter is removed only after proving that
this displayed character vanishes at every omitted nonunit. Thus the
common coefficient is rawPrincipalNormalizedCoefficient b, independent
of k, g and chi, on the unchanged common finite r set.

Only the already implemented reciprocity and character identities are
used. No large-sieve bound, final polynomial identity, kernel estimate
or residue-sum estimate is assumed. Gauss and Fourier coefficient
assembly is separate. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- A single global choice for the actual positive frequency n. -/
noncomputable def rawPrincipalTwoAdicOrder (c : ℕ) [NeZero c] (n : ℕ+) : ℕ :=
  Classical.choose (odd_part_decomposition c (n : ℕ))

noncomputable def rawPrincipalOddPart (c : ℕ) [NeZero c] (n : ℕ+) : ℕ :=
  Classical.choose (Classical.choose_spec (odd_part_decomposition c (n : ℕ)))

theorem rawPrincipalOddPart_spec (c : ℕ) [NeZero c] (n : ℕ+) :
    Odd (rawPrincipalOddPart c n) ∧ rawPrincipalOddPart c n ≠ 0 ∧
      c * (n : ℕ) = 2 ^ rawPrincipalTwoAdicOrder c n * rawPrincipalOddPart c n :=
  Classical.choose_spec (Classical.choose_spec (odd_part_decomposition c (n : ℕ)))

instance rawPrincipalOddPart_neZero (c : ℕ) [NeZero c] (n : ℕ+) :
    NeZero (rawPrincipalOddPart c n) :=
  ⟨(rawPrincipalOddPart_spec c n).2.1⟩

/-- The direction required by the actual principal-family moment API. -/
theorem rawPrincipalOddPart_decomposition (c : ℕ) [NeZero c] (n : ℕ+) :
    2 ^ rawPrincipalTwoAdicOrder c n * rawPrincipalOddPart c n = c * (n : ℕ) :=
  (rawPrincipalOddPart_spec c n).2.2.symm

theorem rawPrincipalOddPart_modulus_dvd (c : ℕ) [NeZero c] (hc8 : 8 ∣ c) (n : ℕ+) :
    8 * rawPrincipalOddPart c n ∣ c * (n : ℕ) ^ 2 :=
  reciprocity_modulus_dvd_denominator c (n : ℕ)
    (rawPrincipalTwoAdicOrder c n) (rawPrincipalOddPart c n) hc8
    (rawPrincipalOddPart_spec c n).1 (rawPrincipalOddPart_spec c n).2.2

/-- Both original signs of k are identified with their actual reciprocity
characters. The sign here belongs to k, independently of the h sign. -/
theorem rawPrincipalJacobiFactor_eq_signedReciprocity
    (c : ℕ) [NeZero c] (n : ℕ+) (k : ℤ) (hkn : k.natAbs = (n : ℕ))
    {r : ℕ} (hr : 0 < r) (hr6 : r.Coprime 6)
    (hrQ : r.Coprime (c * (n : ℕ) ^ 2)) :
    rawPrincipalJacobiFactor c k r =
      signedReciprocityCharacter (decide (k < 0))
        (rawPrincipalTwoAdicOrder c n) (rawPrincipalOddPart c n)
        (r : ZMod (8 * rawPrincipalOddPart c n)) := by
  letI : NeZero r := ⟨hr.ne'⟩
  have hrodd : Odd r :=
    Nat.coprime_two_right.mp (hr6.of_dvd_right (by decide : 2 ∣ 6))
  have hdiv : c * (n : ℕ) ∣ c * (n : ℕ) ^ 2 := by
    simpa only [pow_two, mul_assoc] using Nat.dvd_mul_right (c * (n : ℕ)) (n : ℕ)
  have hrck : r.Coprime (c * (n : ℕ)) := hrQ.of_dvd_right hdiv
  have habs : |k| = ((n : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs] using congrArg (fun a : ℕ => (a : ℤ)) hkn
  by_cases hneg : k < 0
  · have hk : k = -((n : ℕ) : ℤ) := by
      rw [abs_of_neg hneg] at habs
      omega
    simp only [show decide (k < 0) = true by simp [hneg],
      signedReciprocityCharacter, ↓reduceIte]
    rw [rawPrincipalJacobiFactor_eq, hk]
    simpa only [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, mul_neg] using
      negative_jacobi_factor_eq_reciprocityCharacter c (n : ℕ)
        (rawPrincipalTwoAdicOrder c n) (rawPrincipalOddPart c n) r
        (rawPrincipalOddPart_spec c n).1 hrodd (rawPrincipalOddPart_spec c n).2.2 hrck
  · have hk : k = ((n : ℕ) : ℤ) := by
      rw [abs_of_nonneg (le_of_not_gt hneg)] at habs
      exact habs
    simp only [show decide (k < 0) = false by simp [hneg],
      signedReciprocityCharacter, Bool.false_eq_true, ite_false]
    rw [rawPrincipalJacobiFactor_eq, hk]
    simpa only [Int.cast_natCast, Nat.cast_mul] using
      jacobi_factor_eq_reciprocityCharacter c (n : ℕ)
        (rawPrincipalTwoAdicOrder c n) (rawPrincipalOddPart c n) r
        (rawPrincipalOddPart_spec c n).1 hrodd (rawPrincipalOddPart_spec c n).2.2 hrck

/-- On the original good r set, the displayed family character is the
literal chi(r) psi(r) Jacobi_r(c*k), with all three moduli retained. -/
theorem rawPrincipalFamilyCharacter_apply_of_coprime
    (c : ℕ) [NeZero c] (hc8 : 8 ∣ c)
    (x : PrincipalGaussFamilyDatum c) (k : ℤ) (hkn : k.natAbs = (x.1 : ℕ))
    (ψ : DirichletCharacter ℂ c) {r : ℕ}
    (hr : 0 < r) (hr6 : r.Coprime 6) (hrQ : r.Coprime (c * (x.1 : ℕ) ^ 2)) :
    principalGaussFamilyCharacter (decide (k < 0))
        (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
        (rawPrincipalOddPart_modulus_dvd c hc8) ψ x
        (r : ZMod (c * (x.1 : ℕ) ^ 2)) =
      x.2.2 (r : ZMod (c * (x.1 : ℕ) ^ 2 / x.2.1.val)) *
        ψ (r : ZMod c) * rawPrincipalJacobiFactor c k r := by
  letI : NeZero (c * (x.1 : ℕ) ^ 2) :=
    ⟨mul_ne_zero (NeZero.ne c) (pow_ne_zero 2 x.1.pos.ne')⟩
  letI : NeZero (c * (x.1 : ℕ) ^ 2 / x.2.1.val) :=
    ⟨(divisorQuotient_pos x.2.1).ne'⟩
  letI : NeZero (8 * rawPrincipalOddPart c x.1) :=
    ⟨mul_ne_zero (by decide) (rawPrincipalOddPart_spec c x.1).2.1⟩
  have hu : IsUnit (r : ZMod (c * (x.1 : ℕ) ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hrQ
  have hχ := changeLevel_apply_castHom_of_isUnit
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1)
    x.2.2 (r : ZMod (c * (x.1 : ℕ) ^ 2)) hu
  have hψ := changeLevel_apply_castHom_of_isUnit
    (Nat.dvd_mul_right c ((x.1 : ℕ) ^ 2)) ψ
    (r : ZMod (c * (x.1 : ℕ) ^ 2)) hu
  have hrec := changeLevel_apply_castHom_of_isUnit
    (rawPrincipalOddPart_modulus_dvd c hc8 x.1)
    (signedReciprocityCharacter (decide (k < 0))
      (rawPrincipalTwoAdicOrder c x.1) (rawPrincipalOddPart c x.1))
    (r : ZMod (c * (x.1 : ℕ) ^ 2)) hu
  simp only [principalGaussFamilyCharacter, denominatorTwistedCharacter,
    fixedReciprocityTwist, MulChar.mul_apply]
  rw [hχ, hψ, hrec]
  simp only [map_natCast]
  rw [← rawPrincipalJacobiFactor_eq_signedReciprocity c x.1 k hkn hr hr6 hrQ]
  ring

/-- The original coprimality mask equals the displayed character's actual
nonunit zeros. The coefficient on the right is independent of the family. -/
theorem rawPrincipal_common_coefficient_mask
    (c : ℕ) [NeZero c] (hc8 : 8 ∣ c)
    (x : PrincipalGaussFamilyDatum c) (k : ℤ) (hkn : k.natAbs = (x.1 : ℕ))
    (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) {r : ℕ}
    (hr : 0 < r) (hr6 : r.Coprime 6) :
    (if r.Coprime (c * (x.1 : ℕ) ^ 2) then
      RawMellin.commonCoefficient b k ψ r *
        x.2.2 (r : ZMod (c * (x.1 : ℕ) ^ 2 / x.2.1.val)) else 0) =
      rawPrincipalNormalizedCoefficient b r *
        principalGaussFamilyCharacter (decide (k < 0))
          (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
          (rawPrincipalOddPart_modulus_dvd c hc8) ψ x
          (r : ZMod (c * (x.1 : ℕ) ^ 2)) := by
  by_cases hrQ : r.Coprime (c * (x.1 : ℕ) ^ 2)
  · rw [if_pos hrQ, rawPrincipalFamilyCharacter_apply_of_coprime c hc8 x k hkn ψ hr hr6 hrQ]
    unfold RawMellin.commonCoefficient
    ring
  · have hz := (principalGaussFamilyCharacter (decide (k < 0))
        (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
        (rawPrincipalOddPart_modulus_dvd c hc8) ψ x).map_nonunit
      (fun hu => hrQ ((ZMod.isUnit_iff_coprime _ _).mp hu))
    rw [if_neg hrQ, hz, mul_zero]

/-- The actual filtered r polynomial becomes the polynomial on the same
common R. The original positive, squarefree, coprime-to-six support is
retained; no primitive character replaces the displayed one. -/
theorem rawPrincipal_common_polynomial_eq
    (c : ℕ) [NeZero c] (hc8 : 8 ∣ c)
    (x : PrincipalGaussFamilyDatum c) (k : ℤ) (hkn : k.natAbs = (x.1 : ℕ))
    (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ Squarefree r ∧ r.Coprime 6) (s : ℂ) :
    dirichletPolynomial x.2.2 (RawMellin.commonCoefficient b k ψ)
        (R.filter (fun r => r.Coprime (c * (x.1 : ℕ) ^ 2))) s =
      dirichletPolynomial
        (principalGaussFamilyCharacter (decide (k < 0))
          (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
          (rawPrincipalOddPart_modulus_dvd c hc8) ψ x)
        (rawPrincipalNormalizedCoefficient b) R s := by
  unfold dirichletPolynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hrR
  have hr := (hR r hrR).1
  have hm := rawPrincipal_common_coefficient_mask c hc8 x k hkn ψ b hr (hR r hrR).2.2
  simp only [LSeries.term_of_ne_zero hr.ne']
  by_cases hrQ : r.Coprime (c * (x.1 : ℕ) ^ 2)
  · simp only [if_pos hrQ] at hm ⊢
    exact congrArg (fun z : ℂ => z / (r : ℂ) ^ s) hm
  · simp only [if_neg hrQ] at hm ⊢
    rw [← hm, zero_div]

/-- On either fixed signed frequency branch the same global odd parts,
the same coefficient sequence and the same R work for every family datum.
This is the direct form accepted by the cross-frequency principal moment. -/
theorem rawPrincipal_signed_common_polynomial_eq
    (c : ℕ) [NeZero c] (hc8 : 8 ∣ c) (neg : Bool)
    (x : PrincipalGaussFamilyDatum c) (ψ : DirichletCharacter ℂ c)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ Squarefree r ∧ r.Coprime 6) (s : ℂ) :
    dirichletPolynomial x.2.2
        (RawMellin.commonCoefficient b
          (if neg then -((x.1 : ℕ) : ℤ) else ((x.1 : ℕ) : ℤ)) ψ)
        (R.filter (fun r => r.Coprime (c * (x.1 : ℕ) ^ 2))) s =
      dirichletPolynomial
        (principalGaussFamilyCharacter neg
          (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
          (rawPrincipalOddPart_modulus_dvd c hc8) ψ x)
        (rawPrincipalNormalizedCoefficient b) R s := by
  let k : ℤ := if neg then -((x.1 : ℕ) : ℤ) else ((x.1 : ℕ) : ℤ)
  have hn : (0 : ℤ) < ((x.1 : ℕ) : ℤ) := by exact_mod_cast x.1.pos
  have hkn : k.natAbs = (x.1 : ℕ) := by cases neg <;> simp [k]
  have hneg : decide (k < 0) = neg := by
    cases neg <;> simp [k, hn, not_lt_of_ge hn.le]
  simpa only [hneg] using rawPrincipal_common_polynomial_eq c hc8 x k hkn ψ b R hR s

#print axioms rawPrincipalTwoAdicOrder
#print axioms rawPrincipalOddPart
#print axioms rawPrincipalOddPart_spec
#print axioms rawPrincipalOddPart_neZero
#print axioms rawPrincipalOddPart_decomposition
#print axioms rawPrincipalOddPart_modulus_dvd
#print axioms rawPrincipalJacobiFactor_eq_signedReciprocity
#print axioms rawPrincipalFamilyCharacter_apply_of_coprime
#print axioms rawPrincipal_common_coefficient_mask
#print axioms rawPrincipal_common_polynomial_eq
#print axioms rawPrincipal_signed_common_polynomial_eq

end EllipticFirstMoment
