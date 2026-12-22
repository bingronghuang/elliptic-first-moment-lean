import EllipticFirstMoment.ImprimitiveGauss

/-!
# The exact coprimality zeros removed by passage to a primitive character

This records the actual exceptional prime set and expands its indicator into
finite coefficient sequences, for the joint large-sieve step.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q]

noncomputable def removedConductorPrimes (χ : DirichletCharacter ℂ q) : Finset ℕ :=
  q.primeFactors \ χ.conductor.primeFactors

/-- A finite divisibility mask depending only on the chosen prime subset. -/
def divisibilityMask (t : Finset ℕ) (n : ℕ) : ℂ :=
  ∏ p ∈ t, if p ∣ n then 1 else 0

theorem dirichletCharacter_eq_primitive_mul_mask (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      ∏ p ∈ removedConductorPrimes χ, (if p ∣ n then (0 : ℂ) else 1) := by
  by_cases hnq : n.Coprime q
  · have hp : ∀ p ∈ removedConductorPrimes χ, ¬ p ∣ n := by
      intro p hpm hpn
      have hpq := (Finset.mem_sdiff.mp hpm).1
      exact (Nat.not_coprime_of_dvd_of_dvd
        (Nat.prime_of_mem_primeFactors hpq).one_lt hpn
        (Nat.dvd_of_mem_primeFactors hpq)) hnq
    have hprod : (∏ p ∈ removedConductorPrimes χ,
        if p ∣ n then (0 : ℂ) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro p hpm
      exact ite_eq_right (hp p hpm)
    rw [hprod, mul_one]
    have he := changeLevel_apply_castHom_of_isUnit χ.conductor_dvd_level
      χ.primitiveCharacter (n : ZMod q) ((ZMod.isUnit_iff_coprime n q).mpr hnq)
    simpa only [changeLevel_primitiveCharacter, map_natCast] using he
  · have hzero : χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun he => hnq ((ZMod.isUnit_iff_coprime n q).mp he))
    by_cases hnf : n.Coprime χ.conductor
    · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnq
      have hpf : ¬ p ∣ χ.conductor := by
        intro hpf
        exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn hpf) hnf
      have hpm : p ∈ removedConductorPrimes χ := by
        apply Finset.mem_sdiff.mpr
        exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩,
          fun he => hpf (Nat.dvd_of_mem_primeFactors he)⟩
      have hprod : (∏ p ∈ removedConductorPrimes χ,
          if p ∣ n then (0 : ℂ) else 1) = 0 :=
        Finset.prod_eq_zero hpm (ite_eq_left hpn)
      rw [hzero, hprod, mul_zero]
    · have hfzero : χ.primitiveCharacter (n : ZMod χ.conductor) = 0 :=
        MulChar.map_nonunit _
          (fun he => hnf ((ZMod.isUnit_iff_coprime n χ.conductor).mp he))
      rw [hzero, hfzero, zero_mul]

theorem exclusion_mask_eq_sum_subsets (S : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S, if p ∣ n then (0 : ℂ) else 1) =
      ∑ t ∈ S.powerset, (-1 : ℂ) ^ t.card * divisibilityMask t n := by
  have hh (p : ℕ) : (if p ∣ n then (0 : ℂ) else 1) =
      1 - (if p ∣ n then (1 : ℂ) else 0) := by
    split_ifs <;> ring
  simp_rw [hh]
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, divisibilityMask]

theorem dirichletCharacter_primitive_subset_expansion (χ : DirichletCharacter ℂ q)
    (n : ℕ) :
    χ (n : ZMod q) =
      ∑ t ∈ (removedConductorPrimes χ).powerset,
        (-1 : ℂ) ^ t.card * divisibilityMask t n *
          χ.primitiveCharacter (n : ZMod χ.conductor) := by
  rw [dirichletCharacter_eq_primitive_mul_mask, exclusion_mask_eq_sum_subsets]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The finite polynomial with an imprimitive character is an explicit sum
of primitive-character polynomials with subset masks on its coefficients. -/
theorem dirichletPolynomial_primitive_subset_expansion (χ : DirichletCharacter ℂ q)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ s, a n * χ (n : ZMod q)) =
      ∑ t ∈ (removedConductorPrimes χ).powerset, (-1 : ℂ) ^ t.card *
        ∑ n ∈ s, (a n * divisibilityMask t n) *
          χ.primitiveCharacter (n : ZMod χ.conductor) := by
  calc
    _ = ∑ n ∈ s, a n * ∑ t ∈ (removedConductorPrimes χ).powerset,
        (-1 : ℂ) ^ t.card * divisibilityMask t n *
          χ.primitiveCharacter (n : ZMod χ.conductor) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [dirichletCharacter_primitive_subset_expansion χ n]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro n _
      ring

#print axioms dirichletCharacter_eq_primitive_mul_mask
#print axioms dirichletPolynomial_primitive_subset_expansion

end EllipticFirstMoment
