import EllipticFirstMoment.PowerfulIndexDecomposition

set_option autoImplicit false

/-!
# Exact-square primes and the cubefull remainder of a powerful integer

The square base contains exactly the primes of exponent two. All
remaining prime exponents are at least three. Applying these definitions
to powerfulPart h leaves the primes 2 and 3 in smallPrimePart h.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def Cubefull (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n

noncomputable def squarePrimeBase (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 2), p

noncomputable def cubeFullPart (n : ℕ) : ℕ :=
  primeFactorPart (fun p => 3 ≤ n.factorization p) n

theorem squarePrimeBase_pos (n : ℕ) : 0 < squarePrimeBase n :=
  Finset.prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

theorem cubeFullPart_pos (n : ℕ) : 0 < cubeFullPart n := primeFactorPart_pos _ _

theorem squarePrimeBase_factorization (n p : ℕ) :
    (squarePrimeBase n).factorization p = if n.factorization p = 2 then 1 else 0 := by
  let T := n.primeFactors.filter (fun q => n.factorization q = 2)
  have hT (q : ℕ) (hq : q ∈ T) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hmem : p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hsum : (squarePrimeBase n).factorization p = if p ∈ T then 1 else 0 := by
    change (∏ q ∈ T, q).factorization p = _
    rw [Nat.factorization_prod_apply (fun q hq => (hT q hq).ne_zero)]
    calc
      _ = ∑ q ∈ T, if q = p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(hT q hq).factorization]
        simp only [Finsupp.single_apply]
      _ = _ := by simp
  rw [hsum]
  dsimp only [T]
  simp only [Finset.mem_filter, hmem]
  by_cases he : n.factorization p = 2 <;> simp [he]

theorem cubeFullPart_factorization (n p : ℕ) :
    (cubeFullPart n).factorization p =
      if 3 ≤ n.factorization p then n.factorization p else 0 := by
  have h := primeFactorPart_factorization (fun q => 3 ≤ n.factorization q) n p
  by_cases hp : 3 ≤ n.factorization p
  · simpa only [cubeFullPart, if_pos hp] using h
  · simpa only [cubeFullPart, if_neg hp] using h

theorem squarePrimeBase_squarefree (n : ℕ) : Squarefree (squarePrimeBase n) := by
  apply Nat.squarefree_of_factorization_le_one (squarePrimeBase_pos n).ne'
  intro p
  rw [squarePrimeBase_factorization]
  split_ifs <;> norm_num

theorem Cubefull.factorization_ge_three {n p : ℕ} (hn : Cubefull n)
    (hp : p.Prime) (hpn : p ∣ n) : 3 ≤ n.factorization p :=
  (hp.pow_dvd_iff_le_factorization hn.1.ne').mp (hn.2 p hp hpn)

theorem cubeFullPart_cubefull (n : ℕ) : Cubefull (cubeFullPart n) := by
  refine ⟨cubeFullPart_pos n, ?_⟩
  intro p hp hpn
  have he := (hp.dvd_iff_one_le_factorization (cubeFullPart_pos n).ne').mp hpn
  rw [cubeFullPart_factorization] at he
  have hthree : 3 ≤ n.factorization p := by split_ifs at he <;> omega
  apply (hp.pow_dvd_iff_le_factorization (cubeFullPart_pos n).ne').mpr
  rw [cubeFullPart_factorization, if_pos hthree]
  exact hthree

theorem squarePrimeBase_coprime_cubeFullPart (n : ℕ) :
    (squarePrimeBase n).Coprime (cubeFullPart n) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpt
  have hm := (hp.dvd_iff_one_le_factorization (squarePrimeBase_pos n).ne').mp hpm
  have ht := (hp.dvd_iff_one_le_factorization (cubeFullPart_pos n).ne').mp hpt
  rw [squarePrimeBase_factorization] at hm
  rw [cubeFullPart_factorization] at ht
  split_ifs at hm ht <;> omega

theorem Powerful.squarePrimeBase_sq_mul_cubeFullPart {n : ℕ} (hn : Powerful n) :
    squarePrimeBase n ^ 2 * cubeFullPart n = n := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (pow_ne_zero _ (squarePrimeBase_pos n).ne') (cubeFullPart_pos n).ne') hn.1.ne'
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (squarePrimeBase_pos n).ne')
    (cubeFullPart_pos n).ne', Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    squarePrimeBase_factorization, cubeFullPart_factorization]
  by_cases hp : p ∈ n.primeFactors
  · have htwo := hn.factorization_ge_two (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    split_ifs <;> omega
  · have he : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    simp [he]

theorem squarePrimeBase_powerfulPart_prime_dvd_iff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ squarePrimeBase (powerfulPart n) ↔
      p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 2 := by
  rw [hp.dvd_iff_one_le_factorization (squarePrimeBase_pos (powerfulPart n)).ne',
    squarePrimeBase_factorization]
  simp only [powerfulPart, primeFactorPart_factorization]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases hv2 : 2 ≤ n.factorization p
  · by_cases he : n.factorization p = 2 <;> simp [h2, h3, hv2, he]
  · have he : n.factorization p ≠ 2 := by omega
    simp [h2, h3, hv2, he]

noncomputable def powerfulSquareCubeParameters (n : {n : ℕ // Powerful n}) : ℕ × ℕ :=
  (squarePrimeBase n.val, cubeFullPart n.val)

theorem powerfulSquareCubeParameters_injective : Function.Injective powerfulSquareCubeParameters := by
  intro n m h
  apply Subtype.ext
  have he := congrArg (fun z : ℕ × ℕ => z.1 ^ 2 * z.2) h
  simpa only [powerfulSquareCubeParameters,
    n.property.squarePrimeBase_sq_mul_cubeFullPart,
    m.property.squarePrimeBase_sq_mul_cubeFullPart] using he

#print axioms Cubefull
#print axioms squarePrimeBase
#print axioms cubeFullPart
#print axioms squarePrimeBase_pos
#print axioms cubeFullPart_pos
#print axioms squarePrimeBase_factorization
#print axioms cubeFullPart_factorization
#print axioms squarePrimeBase_squarefree
#print axioms Cubefull.factorization_ge_three
#print axioms cubeFullPart_cubefull
#print axioms squarePrimeBase_coprime_cubeFullPart
#print axioms Powerful.squarePrimeBase_sq_mul_cubeFullPart
#print axioms squarePrimeBase_powerfulPart_prime_dvd_iff
#print axioms powerfulSquareCubeParameters
#print axioms powerfulSquareCubeParameters_injective

end EllipticFirstMoment
