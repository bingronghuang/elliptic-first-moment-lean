import EllipticFirstMoment.CommonCharacterCoefficients
import EllipticFirstMoment.ActualConductorFiber
import Mathlib.Tactic.Push

/-! # Full coprimality expansion with exact radical-divisor indices

The indicator includes every prime in the displayed level. Prime-subset
products are genuinely in bijection with the divisors of its radical,
so the outer index is the actual squarefree divisor `z`, with no hidden
multiplicity. The last identity specializes to the level `c k²` and
uses exactly the divisors of `rad(c k)`.

The substitution `n = z l` and its square-root coefficient factor are
separate subsequent steps. Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem dirichletCharacter_eq_primitive_mul_full_mask {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      ∏ p ∈ q.primeFactors, (if p ∣ n then (0 : ℂ) else 1) := by
  by_cases hnq : n.Coprime q
  · have hprod : (∏ p ∈ q.primeFactors, if p ∣ n then (0 : ℂ) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      apply if_neg
      intro hpn
      exact (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
        hpn (Nat.dvd_of_mem_primeFactors hp)) hnq
    rw [hprod, mul_one]
    have he := changeLevel_apply_castHom_of_isUnit χ.conductor_dvd_level
      χ.primitiveCharacter (n : ZMod q) ((ZMod.isUnit_iff_coprime n q).mpr hnq)
    simpa only [changeLevel_primitiveCharacter, map_natCast] using he
  · have hzero : χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun he => hnq ((ZMod.isUnit_iff_coprime n q).mp he))
    obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnq
    have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
    have hprod : (∏ p ∈ q.primeFactors, if p ∣ n then (0 : ℂ) else 1) = 0 :=
      Finset.prod_eq_zero hpm (if_pos hpn)
    rw [hzero, hprod, mul_zero]

theorem dirichletPolynomial_primitive_full_subset_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ s, a n * χ (n : ZMod q)) =
      ∑ t ∈ q.primeFactors.powerset, (-1 : ℂ) ^ t.card *
        ∑ n ∈ s, (a n * divisibilityMask t n) *
          χ.primitiveCharacter (n : ZMod χ.conductor) := by
  calc
    _ = ∑ n ∈ s, a n * (χ.primitiveCharacter (n : ZMod χ.conductor) *
        ∑ t ∈ q.primeFactors.powerset, (-1 : ℂ) ^ t.card * divisibilityMask t n) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [dirichletCharacter_eq_primitive_mul_full_mask χ n, exclusion_mask_eq_sum_subsets]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro n _
      ring

theorem prime_subset_product_dvd_iff (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime) (n : ℕ) :
    (∏ p ∈ t, p) ∣ n ↔ ∀ p ∈ t, p ∣ n := by
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem id hp).trans h
  · intro h
    by_cases hn : n = 0
    · rw [hn]
      exact dvd_zero _
    · have hsub : t ⊆ n.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hn⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd

theorem divisibilityMask_eq_dvd_product (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime) (n : ℕ) :
    divisibilityMask t n = if (∏ p ∈ t, p) ∣ n then 1 else 0 := by
  unfold divisibilityMask
  by_cases hz : (∏ p ∈ t, p) ∣ n
  · rw [if_pos hz]
    apply Finset.prod_eq_one
    intro p hp
    exact if_pos ((prime_subset_product_dvd_iff t ht n).mp hz p hp)
  · rw [if_neg hz]
    have hnot : ¬ ∀ p ∈ t, p ∣ n := fun h => hz ((prime_subset_product_dvd_iff t ht n).mpr h)
    push_neg at hnot
    obtain ⟨p, hp, hpn⟩ := hnot
    exact Finset.prod_eq_zero hp (if_neg hpn)

theorem primeFactors_subset_product_injective (q : ℕ) :
    Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (q.primeFactors.powerset : Set (Finset ℕ)) := by
  intro s hs t ht he
  have hsprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs) hp)
  have htprime : ∀ p ∈ t, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)
  exact (Nat.primeFactors_prod hsprime).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod htprime))

/-- Exact equality of the outer index sets, not merely an upper bound
for the number of subset terms. -/
theorem primeFactors_powerset_product_image (q : ℕ) :
    q.primeFactors.powerset.image (fun t : Finset ℕ => ∏ p ∈ t, p) =
      (∏ p ∈ q.primeFactors, p).divisors := by
  have hrad := Nat.squarefree_prod_primeFactors q
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr
      ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), hrad.ne_zero⟩
  · intro hz
    have hzdvd := (Nat.mem_divisors.mp hz).1
    have hzsf : Squarefree z := hrad.squarefree_of_dvd hzdvd
    have hzsub : z.primeFactors ⊆ q.primeFactors := by
      simpa only [Nat.primeFactors_prod_primeFactors] using
        Nat.primeFactors_mono hzdvd hrad.ne_zero
    exact Finset.mem_image.mpr ⟨z.primeFactors, Finset.mem_powerset.mpr hzsub,
      Nat.prod_primeFactors_of_squarefree hzsf⟩

theorem dirichletPolynomial_primitive_full_divisor_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ s, a n * χ (n : ZMod q)) =
      ∑ z ∈ (∏ p ∈ q.primeFactors, p).divisors, (-1 : ℂ) ^ z.primeFactors.card *
        ∑ n ∈ s, (a n * (if z ∣ n then 1 else 0)) *
          χ.primitiveCharacter (n : ZMod χ.conductor) := by
  rw [dirichletPolynomial_primitive_full_subset_expansion,
    ← primeFactors_powerset_product_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t ht
    have htprime : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)
    simp only [Nat.primeFactors_prod htprime, divisibilityMask_eq_dvd_product t htprime]
  · exact primeFactors_subset_product_injective q

theorem primeFactors_mul_sq_eq_mul {c k : ℕ} [NeZero c] [NeZero k] :
    (c * k ^ 2).primeFactors = (c * k).primeFactors := by
  rw [Nat.primeFactors_mul (NeZero.ne c) (pow_ne_zero 2 (NeZero.ne k)),
    Nat.primeFactors_pow k (by decide : 2 ≠ 0),
    Nat.primeFactors_mul (NeZero.ne c) (NeZero.ne k)]

/-- The full `(n,c k)=1` indicator for the actual displayed character
at `c k²`, with the precise radical-divisor indices used by the residue
polynomial. No prime depending on `k` is omitted from the expansion. -/
theorem denominatorTwistedCharacter_full_divisor_expansion
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ψ : DirichletCharacter ℂ c)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
    (∑ n ∈ s, a n * θ (n : ZMod (c * k ^ 2))) =
      ∑ z ∈ (∏ p ∈ (c * k).primeFactors, p).divisors, (-1 : ℂ) ^ z.primeFactors.card *
        ∑ n ∈ s, (a n * (if z ∣ n then 1 else 0)) *
          θ.primitiveCharacter (n : ZMod θ.conductor) := by
  dsimp only
  simpa only [primeFactors_mul_sq_eq_mul] using
    dirichletPolynomial_primitive_full_divisor_expansion
      (denominatorTwistedCharacter hq χ neg v m hm ψ) s a

#print axioms dirichletCharacter_eq_primitive_mul_full_mask
#print axioms dirichletPolynomial_primitive_full_subset_expansion
#print axioms prime_subset_product_dvd_iff
#print axioms divisibilityMask_eq_dvd_product
#print axioms primeFactors_subset_product_injective
#print axioms primeFactors_powerset_product_image
#print axioms dirichletPolynomial_primitive_full_divisor_expansion
#print axioms denominatorTwistedCharacter_full_divisor_expansion

end EllipticFirstMoment
