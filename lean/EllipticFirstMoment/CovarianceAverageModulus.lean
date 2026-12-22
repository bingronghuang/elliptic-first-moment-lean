import EllipticFirstMoment.CovarianceCutoffCompleteMass

set_option autoImplicit false

/-! Enlarging the high-prime residue modulus leaves the actual complete
covariance average unchanged. Extra primes have zero coefficient indices,
no discriminant or common-twist factor, and complete local average one.
The cutoff modulus is thereby identified with the smaller period built
from the prime support of each individual m,n,q,g. This statement is not
an estimate for the completion error. Draft awaiting coordinated build. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covariancePrimeAverageAt (p q g : ℕ) (e : ℕ × ℕ) : ℝ :=
  if hp : p.Prime then @covarianceActualPrimeAverage p ⟨hp⟩ q g e else 1

theorem covariancePrimeAverageAt_eq {p : ℕ} [Fact p.Prime] (q g : ℕ) (e : ℕ × ℕ) :
    covariancePrimeAverageAt p q g e = covarianceActualPrimeAverage p q g e := by
  simp only [covariancePrimeAverageAt, dif_pos (Fact.out : p.Prime)]

theorem covariancePrimeAverageAt_zero_zero {p : ℕ} (hp : p.Prime) (q g : ℕ)
    (hq : ¬ p ∣ q) (hg : ¬ p ∣ g) : covariancePrimeAverageAt p q g (0, 0) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [covariancePrimeAverageAt_eq, covarianceActualPrimeAverage_unramified q g _ hq hg,
    covarianceLocalAverage_zero_zero]

theorem covariance_actual_complete_average_eq_finset_product {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P) :
    covarianceActualCompleteAverage P hp m n q g =
      covarianceExponentLocalAverage P hp q g none
        ((m.factorization 2, n.factorization 2), (m.factorization 3, n.factorization 3)) *
      ∏ p ∈ P, covariancePrimeAverageAt p q g (m.factorization p, n.factorization p) := by
  rw [covariance_complete_average_eq_exponent_product hm hn hq hg P hp hp3
    hmP hnP hqP hgP, Fintype.prod_option]
  congr 1
  rw [← Finset.prod_coe_sort P
    (fun p => covariancePrimeAverageAt p q g (m.factorization p, n.factorization p))]
  apply Finset.prod_congr rfl
  intro p hpU
  letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
  exact (covariancePrimeAverageAt_eq q g (m.factorization p.val, n.factorization p.val)).symm

/-- Only genuine support containment is assumed. Every new local
factor is proved to equal one before removing it from the product. -/
theorem covariance_actual_complete_average_enlarge {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (P Q : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (hp3 : ∀ p ∈ P, 3 < p) (hQ3 : ∀ p ∈ Q, 3 < p) (hPQ : P ⊆ Q)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P) :
    covarianceActualCompleteAverage P hp m n q g =
      covarianceActualCompleteAverage Q hQ m n q g := by
  rw [covariance_actual_complete_average_eq_finset_product hm hn hq hg P hp hp3
      hmP hnP hqP hgP,
    covariance_actual_complete_average_eq_finset_product hm hn hq hg Q hQ hQ3
      (fun p hpm hp3 => hPQ (hmP p hpm hp3))
      (fun p hpn hp3 => hPQ (hnP p hpn hp3)) (hqP.trans hPQ) (hgP.trans hPQ)]
  change covarianceExponentLocalAverage P hp q g none
    ((m.factorization 2, n.factorization 2), (m.factorization 3, n.factorization 3)) * _ =
    covarianceExponentLocalAverage P hp q g none
    ((m.factorization 2, n.factorization 2), (m.factorization 3, n.factorization 3)) * _
  congr 1
  apply Finset.prod_subset hPQ
  intro p hpQ hpnot
  have hmnot : p ∉ m.primeFactors := fun hpm => hpnot (hmP p hpm (hQ3 p hpQ))
  have hnnot : p ∉ n.primeFactors := fun hpn => hpnot (hnP p hpn (hQ3 p hpQ))
  have hm0 : m.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hmnot
  have hn0 : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hnnot
  have hpq : ¬ p ∣ q := fun hpd => hpnot (hqP
    (Nat.mem_primeFactors.mpr ⟨hQ p hpQ, hpd, hq.ne_zero⟩))
  have hpg : ¬ p ∣ g := fun hpd => hpnot (hgP
    (Nat.mem_primeFactors.mpr ⟨hQ p hpQ, hpd, hg.ne_zero⟩))
  rw [hm0, hn0]
  exact covariancePrimeAverageAt_zero_zero (hQ p hpQ) q g hpq hpg

def covarianceIndexPrimeSupport (m n q g : ℕ) : Finset ℕ :=
  ((m.primeFactors ∪ n.primeFactors) ∪ (q.primeFactors ∪ g.primeFactors)).filter (fun p => 3 < p)

theorem covarianceIndexPrimeSupport_prime (m n q g p : ℕ)
    (hp : p ∈ covarianceIndexPrimeSupport m n q g) : p.Prime := by
  have hu := (Finset.mem_filter.mp hp).1
  simp only [Finset.mem_union] at hu
  rcases hu with (hm | hn) | (hq | hg)
  · exact Nat.prime_of_mem_primeFactors hm
  · exact Nat.prime_of_mem_primeFactors hn
  · exact Nat.prime_of_mem_primeFactors hq
  · exact Nat.prime_of_mem_primeFactors hg

theorem covarianceIndexPrimeSupport_gt_three (m n q g p : ℕ)
    (hp : p ∈ covarianceIndexPrimeSupport m n q g) : 3 < p :=
  (Finset.mem_filter.mp hp).2

theorem covarianceIndexPrimeSupport_subset {m n q g : ℕ} (P : Finset ℕ)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P) :
    covarianceIndexPrimeSupport m n q g ⊆ P := by
  intro p hp
  obtain ⟨hu, hp3⟩ := Finset.mem_filter.mp hp
  simp only [Finset.mem_union] at hu
  rcases hu with (hm | hn) | (hq | hg)
  · exact hmP p hm hp3
  · exact hnP p hn hp3
  · exact hqP hq
  · exact hgP hg

noncomputable def covarianceIndexCompleteAverage (m n q g : ℕ) : ℝ :=
  covarianceActualCompleteAverage (covarianceIndexPrimeSupport m n q g)
    (covarianceIndexPrimeSupport_prime m n q g) m n q g

theorem covariance_actual_complete_average_eq_index_average {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P) :
    covarianceActualCompleteAverage P hp m n q g = covarianceIndexCompleteAverage m n q g := by
  symm
  apply covariance_actual_complete_average_enlarge hm hn hq hg
    (covarianceIndexPrimeSupport m n q g) P (covarianceIndexPrimeSupport_prime m n q g) hp
    (covarianceIndexPrimeSupport_gt_three m n q g) hp3
    (covarianceIndexPrimeSupport_subset P hmP hnP hqP hgP)
  · intro p hpm hp3
    simp only [covarianceIndexPrimeSupport, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inl (Or.inl hpm), hp3⟩
  · intro p hpn hp3
    simp only [covarianceIndexPrimeSupport, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inl (Or.inr hpn), hp3⟩
  · intro p hpq
    simp only [covarianceIndexPrimeSupport, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inr (Or.inl hpq), hp3 p (hqP hpq)⟩
  · intro p hpg
    simp only [covarianceIndexPrimeSupport, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inr (Or.inr hpg), hp3 p (hgP hpg)⟩

/-- The large common cutoff modulus and the smaller per-index modulus
give the same actual average. The latter is the one to use for the
completion of a fixed coefficient pair. -/
theorem covariance_cutoff_average_eq_index_average {N d₁ d₂ m n : ℕ}
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁6 : d₁.Coprime 6) (hd₂6 : d₂.Coprime 6)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmN : m ≤ N) (hnN : n ≤ N) :
    covarianceCutoffActualAverage N d₁ d₂ m n =
      covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) := by
  exact covariance_actual_complete_average_eq_index_average hm hn
    (covarianceTwistQuotient_squarefree hd₁ hd₂)
    (hd₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂))
    (covarianceCutoffPrimeSet N (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂))
    (covarianceCutoffPrimeSet_prime N (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂))
    (covarianceCutoffPrimeSet_gt_three (covarianceTwistQuotient_coprime_six hd₁6 hd₂6)
      (hd₁6.of_dvd_left (Nat.gcd_dvd_left d₁ d₂)))
    (covarianceCutoffPrimeSet_contains_index hmN) (covarianceCutoffPrimeSet_contains_index hnN)
    (covarianceCutoffPrimeSet_contains_q N _ _) (covarianceCutoffPrimeSet_contains_g N _ _)

theorem covariance_index_complete_mass_small_power (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceIndexCompleteAverage mn.1 mn.2
            (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
              Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (η - 1) * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := covariance_cutoff_complete_mass_small_power hH hη
  refine ⟨C, hC, ?_⟩
  intro d₁ d₂ hd₁ hd₂ hd₁6 hd₂6 N hN
  have he : (∑ mn ∈ covarianceIndexBox N,
      |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
        (|covarianceIndexCompleteAverage mn.1 mn.2
          (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) =
      ∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceCutoffActualAverage N d₁ d₂ mn.1 mn.2| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro mn hmn
    obtain ⟨hm, hn⟩ := covarianceIndexBox_pos hmn
    obtain ⟨hmN, hnN⟩ := covarianceIndexBox_upper hmn
    rw [covariance_cutoff_average_eq_index_average hd₁ hd₂ hd₁6 hd₂6 hm hn hmN hnN]
  rw [he]
  exact hbound d₁ d₂ hd₁ hd₂ hd₁6 hd₂6 N hN

#print axioms covariancePrimeAverageAt
#print axioms covariancePrimeAverageAt_eq
#print axioms covariancePrimeAverageAt_zero_zero
#print axioms covariance_actual_complete_average_eq_finset_product
#print axioms covariance_actual_complete_average_enlarge
#print axioms covarianceIndexPrimeSupport
#print axioms covarianceIndexPrimeSupport_prime
#print axioms covarianceIndexPrimeSupport_gt_three
#print axioms covarianceIndexPrimeSupport_subset
#print axioms covarianceIndexCompleteAverage
#print axioms covariance_actual_complete_average_eq_index_average
#print axioms covariance_cutoff_average_eq_index_average
#print axioms covariance_index_complete_mass_small_power

end EllipticFirstMoment
