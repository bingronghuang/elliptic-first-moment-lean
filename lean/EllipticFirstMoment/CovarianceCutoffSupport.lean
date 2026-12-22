import EllipticFirstMoment.CovarianceCompleteGrowth

set_option autoImplicit false

/-! A concrete common residue modulus for the entire finite m,n box.
It contains the high primes up to the cutoff and every twist prime,
including twist primes larger than the cutoff. All support and size
conditions for the complete-mass estimate are proved from this set.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def covarianceCutoffPrimeSet (N q g : ℕ) : Finset ℕ :=
  ((Finset.Icc 4 N).filter Nat.Prime ∪ q.primeFactors) ∪ g.primeFactors

theorem mem_covarianceCutoffPrimeSet {N q g p : ℕ} :
    p ∈ covarianceCutoffPrimeSet N q g ↔
      (4 ≤ p ∧ p ≤ N ∧ p.Prime) ∨ p ∈ q.primeFactors ∨ p ∈ g.primeFactors := by
  simp only [covarianceCutoffPrimeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem covarianceCutoffPrimeSet_prime (N q g : ℕ) (p : ℕ)
    (hp : p ∈ covarianceCutoffPrimeSet N q g) : p.Prime := by
  rcases mem_covarianceCutoffPrimeSet.mp hp with ⟨_, _, hprime⟩ | hq | hg
  · exact hprime
  · exact Nat.prime_of_mem_primeFactors hq
  · exact Nat.prime_of_mem_primeFactors hg

theorem prime_factor_gt_three_of_coprime_six {n p : ℕ} (hn : n.Coprime 6)
    (hp : p ∈ n.primeFactors) : 3 < p := by
  have hc := hn.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ≠ 2 := by intro he; rw [he] at hc; norm_num at hc
  have h3 : p ≠ 3 := by intro he; rw [he] at hc; norm_num at hc
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

theorem covarianceCutoffPrimeSet_gt_three {N q g : ℕ}
    (hq : q.Coprime 6) (hg : g.Coprime 6) (p : ℕ)
    (hp : p ∈ covarianceCutoffPrimeSet N q g) : 3 < p := by
  rcases mem_covarianceCutoffPrimeSet.mp hp with ⟨h4, _, _⟩ | hpq | hpg
  · omega
  · exact prime_factor_gt_three_of_coprime_six hq hpq
  · exact prime_factor_gt_three_of_coprime_six hg hpg

theorem covarianceCutoffPrimeSet_contains_q (N q g : ℕ) :
    q.primeFactors ⊆ covarianceCutoffPrimeSet N q g := by
  intro p hp
  exact mem_covarianceCutoffPrimeSet.mpr (Or.inr (Or.inl hp))

theorem covarianceCutoffPrimeSet_contains_g (N q g : ℕ) :
    g.primeFactors ⊆ covarianceCutoffPrimeSet N q g := by
  intro p hp
  exact mem_covarianceCutoffPrimeSet.mpr (Or.inr (Or.inr hp))

theorem covarianceCutoffPrimeSet_contains_index {N n q g : ℕ}
    (hn : n ≤ N) (p : ℕ) (hp : p ∈ n.primeFactors) (hp3 : 3 < p) :
    p ∈ covarianceCutoffPrimeSet N q g := by
  have hpn := Nat.le_of_mem_primeFactors hp
  exact mem_covarianceCutoffPrimeSet.mpr (Or.inl ⟨by omega, hpn.trans hn,
    Nat.prime_of_mem_primeFactors hp⟩)

theorem covarianceCutoffPrimeSet_unrestricted_le (N q g p : ℕ)
    (hp : p ∈ covarianceCutoffPrimeSet N q g) (hq : ¬ p ∣ q) (hg : ¬ p ∣ g) : p ≤ N := by
  rcases mem_covarianceCutoffPrimeSet.mp hp with ⟨_, hN, _⟩ | hpq | hpg
  · exact hN
  · exact False.elim (hq (Nat.dvd_of_mem_primeFactors hpq))
  · exact False.elim (hg (Nat.dvd_of_mem_primeFactors hpg))

def covarianceIndexBox (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N).product (Finset.Icc 1 N)

def covarianceNonzeroCharacterBox (N d₁ d₂ : ℕ) : Finset (ℕ × ℕ) :=
  (covarianceIndexBox N).filter (fun mn =>
    jacobiSym (mn.1 : ℤ) d₁ ≠ 0 ∧ jacobiSym (mn.2 : ℤ) d₂ ≠ 0)

theorem covarianceIndexBox_pos {N : ℕ} {mn : ℕ × ℕ}
    (hmn : mn ∈ covarianceIndexBox N) : mn.1 ≠ 0 ∧ mn.2 ≠ 0 := by
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
  exact ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
    by have := (Finset.mem_Icc.mp hn).1; omega⟩

theorem covarianceIndexBox_upper {N : ℕ} {mn : ℕ × ℕ}
    (hmn : mn ∈ covarianceIndexBox N) : mn.1 ≤ N ∧ mn.2 ≤ N := by
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
  exact ⟨(Finset.mem_Icc.mp hm).2, (Finset.mem_Icc.mp hn).2⟩

theorem jacobiSym_real_abs_le_one (a : ℤ) (d : ℕ) : |(jacobiSym a d : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a d with h | h | h <;> rw [h] <;> norm_num

theorem jacobiSym_real_abs_eq_one_of_ne_zero {a : ℤ} {d : ℕ}
    (h : jacobiSym a d ≠ 0) : |(jacobiSym a d : ℝ)| = 1 := by
  rcases jacobiSym.trichotomy a d with h0 | h1 | hm1
  · exact False.elim (h h0)
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- Removing the zero character terms is an exact identity, including
the original two independent cutoffs. -/
theorem covariance_character_box_sum_eq (N d₁ d₂ : ℕ) (F : (ℕ × ℕ) → ℝ) :
    (∑ mn ∈ covarianceIndexBox N,
      |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| * F mn) =
        ∑ mn ∈ covarianceNonzeroCharacterBox N d₁ d₂, F mn := by
  rw [covarianceNonzeroCharacterBox, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mn hmn
  by_cases hχ : jacobiSym (mn.1 : ℤ) d₁ ≠ 0 ∧ jacobiSym (mn.2 : ℤ) d₂ ≠ 0
  · rw [if_pos hχ, abs_mul, jacobiSym_real_abs_eq_one_of_ne_zero hχ.1,
      jacobiSym_real_abs_eq_one_of_ne_zero hχ.2, one_mul, one_mul]
  · rw [if_neg hχ]
    by_cases h1 : jacobiSym (mn.1 : ℤ) d₁ = 0
    · simp only [h1, Int.cast_zero, zero_mul, abs_zero]
    · have h2 : jacobiSym (mn.2 : ℤ) d₂ = 0 := by
        by_contra h2
        exact hχ ⟨h1, h2⟩
      simp only [h2, Int.cast_zero, mul_zero, abs_zero, zero_mul]

#print axioms covarianceCutoffPrimeSet
#print axioms mem_covarianceCutoffPrimeSet
#print axioms covarianceCutoffPrimeSet_prime
#print axioms prime_factor_gt_three_of_coprime_six
#print axioms covarianceCutoffPrimeSet_gt_three
#print axioms covarianceCutoffPrimeSet_contains_q
#print axioms covarianceCutoffPrimeSet_contains_g
#print axioms covarianceCutoffPrimeSet_contains_index
#print axioms covarianceCutoffPrimeSet_unrestricted_le
#print axioms covarianceIndexBox
#print axioms covarianceNonzeroCharacterBox
#print axioms covarianceIndexBox_pos
#print axioms covarianceIndexBox_upper
#print axioms jacobiSym_real_abs_le_one
#print axioms jacobiSym_real_abs_eq_one_of_ne_zero
#print axioms covariance_character_box_sum_eq

end EllipticFirstMoment
