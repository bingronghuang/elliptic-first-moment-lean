import EllipticFirstMoment.CovarianceAverageModulus
import EllipticFirstMoment.CovarianceActualLocalCases
import EllipticFirstMoment.CovarianceTailDecomposition

set_option autoImplicit false

/-!
# The exact vanishing of the non-head complete covariance mean

A nontrivial remaining squarefree factor has a prime p outside ell.
Its exponent in m*n is one, and p does not divide either q or g.
The actual local mean is therefore an odd unramified coefficient
average and vanishes. The proved complete CRT product gives zero for
the original per-index mean. There is no analytic input in this step.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem covariancePrimeAverageAt_unramified_odd {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (q g : ℕ) (e : ℕ × ℕ)
    (hq : ¬ p ∣ q) (hg : ¬ p ∣ g) (he : Odd (e.1 + e.2)) :
    covariancePrimeAverageAt p q g e = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [covariancePrimeAverageAt_eq, covarianceActualPrimeAverage_unramified q g e hq hg]
  exact covarianceLocalAverage_odd hp2 (fun _ _ => 1) (fun _u _hu _a _b => rfl) he

/-- Outside the periodic-head branch the genuine complete mean is zero.
The two support hypotheses are the same as in the head mean theorem. -/
theorem covarianceIndexCompleteAverage_zero_of_not_head {m n q g ell : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (htail : ¬ squarefreePart (m * n) ∣ ell) :
    covarianceIndexCompleteAverage m n q g = 0 := by
  have hmn : 0 < m * n := Nat.pos_of_ne_zero (mul_ne_zero hm hn)
  have hR := (covarianceRemainingSquarefree_gt_one_iff ell (m * n)).mpr htail
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hR.ne'
  have hps : p ∣ squarefreePart (m * n) :=
    hpr.trans (covarianceRemainingSquarefree_dvd ell (m * n))
  have hfactor : (p ≠ 2 ∧ p ≠ 3 ∧ (m * n).factorization p = 1) ∧ p ∣ m * n :=
    (primeFactorPart_prime_dvd hmn hp).mp hps
  have hp2 : p ≠ 2 := hfactor.1.1
  have hp3 : 3 < p := by have := hp.two_le; have := hfactor.1.2.1; omega
  have hexp : m.factorization p + n.factorization p = 1 := by
    simpa only [Nat.factorization_mul hm hn, Finsupp.add_apply] using hfactor.1.2.2
  have hpell : ¬ p ∣ ell := by
    have hc := (covarianceRemainingSquarefree_coprime_ell ell (m * n)).of_dvd_left hpr
    exact hp.coprime_iff_not_dvd.mp hc
  have hpq : ¬ p ∣ q := fun h => hpell (h.trans hqell)
  have hpg : ¬ p ∣ g := fun h => hpell (h.trans hgell)
  let S := covarianceIndexPrimeSupport m n q g
  have hpS : p ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_left _ ?_, hp3⟩
    rcases hp.dvd_mul.mp hfactor.2 with hpm | hpn
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)
  have hlocal : covariancePrimeAverageAt p q g (m.factorization p, n.factorization p) = 0 :=
    covariancePrimeAverageAt_unramified_odd hp hp2 q g _ hpq hpg (by
      change Odd (m.factorization p + n.factorization p)
      rw [hexp]
      decide)
  have hprod : (∏ l ∈ S,
      covariancePrimeAverageAt l q g (m.factorization l, n.factorization l)) = 0 :=
    Finset.prod_eq_zero hpS hlocal
  have hmS : ∀ l ∈ m.primeFactors, 3 < l → l ∈ S := by
    intro l hl hl3
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hl), hl3⟩
  have hnS : ∀ l ∈ n.primeFactors, 3 < l → l ∈ S := by
    intro l hl hl3
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hl), hl3⟩
  have hqS : q.primeFactors ⊆ S := by
    intro l hl
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hl), hq3 l hl⟩
  have hgS : g.primeFactors ⊆ S := by
    intro l hl
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ hl), hg3 l hl⟩
  unfold covarianceIndexCompleteAverage
  rw [covariance_actual_complete_average_eq_finset_product hm hn hq hg S
    (covarianceIndexPrimeSupport_prime m n q g)
    (covarianceIndexPrimeSupport_gt_three m n q g) hmS hnS hqS hgS,
    hprod, mul_zero]

#print axioms covariancePrimeAverageAt_unramified_odd
#print axioms covarianceIndexCompleteAverage_zero_of_not_head

end EllipticFirstMoment
