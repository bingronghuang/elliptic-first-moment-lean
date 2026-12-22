import EllipticFirstMoment.CovarianceHeadCompletion
import EllipticFirstMoment.HeadPowerfulSeries

set_option autoImplicit false

/-!
# The actual squarefree variable outside the twist modulus

The factor gcd(squarefreePart(t),ell) is moved into the periodic head.
The resulting positive head and squarefree tail multiply back to t.
The tail is prime to the twist modulus, to six, and to the head; the
squarefree part of the head divides ell. These statements supply the
arithmetic conditions used by the actual covariance allocation blocks.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covarianceMovedSquarefree (ell t : ℕ) : ℕ :=
  (squarefreePart t).gcd ell

noncomputable def covarianceRemainingSquarefree (ell t : ℕ) : ℕ :=
  squarefreePart t / covarianceMovedSquarefree ell t

noncomputable def covariancePeriodicHead (ell t : ℕ) : ℕ :=
  (smallPrimePart t * powerfulPart t) * covarianceMovedSquarefree ell t

theorem covarianceMovedSquarefree_pos (ell t : ℕ) :
    0 < covarianceMovedSquarefree ell t :=
  Nat.gcd_pos_of_pos_left ell (squarefreePart_pos t)

theorem covarianceMovedSquarefree_dvd (ell t : ℕ) :
    covarianceMovedSquarefree ell t ∣ squarefreePart t ∧
      covarianceMovedSquarefree ell t ∣ ell :=
  ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

theorem covarianceRemainingSquarefree_pos (ell t : ℕ) :
    0 < covarianceRemainingSquarefree ell t := by
  apply Nat.div_pos
  · exact Nat.le_of_dvd (squarefreePart_pos t) (covarianceMovedSquarefree_dvd ell t).1
  · exact covarianceMovedSquarefree_pos ell t

theorem covarianceRemainingSquarefree_dvd (ell t : ℕ) :
    covarianceRemainingSquarefree ell t ∣ squarefreePart t :=
  Nat.div_dvd_of_dvd (covarianceMovedSquarefree_dvd ell t).1

theorem covarianceRemainingSquarefree_squarefree (ell t : ℕ) :
    Squarefree (covarianceRemainingSquarefree ell t) :=
  (squarefreePart_squarefree t).squarefree_of_dvd (covarianceRemainingSquarefree_dvd ell t)

theorem covarianceRemainingSquarefree_coprime_ell (ell t : ℕ) :
    (covarianceRemainingSquarefree ell t).Coprime ell :=
  Nat.coprime_div_gcd_of_squarefree (squarefreePart_squarefree t)

theorem covarianceRemainingSquarefree_coprime_six (ell : ℕ) {t : ℕ} (ht : 0 < t) :
    (covarianceRemainingSquarefree ell t).Coprime 6 :=
  (squarefreePart_coprime_six ht).of_dvd_left (covarianceRemainingSquarefree_dvd ell t)

theorem covariancePeriodicHead_pos (ell t : ℕ) : 0 < covariancePeriodicHead ell t :=
  mul_pos (mul_pos (smallPrimePart_pos t) (powerfulPart_pos t)) (covarianceMovedSquarefree_pos ell t)

/-- The original product index, including all small prime powers, is recovered exactly. -/
theorem covariance_head_tail_product (ell : ℕ) {t : ℕ} (ht : 0 < t) :
    covariancePeriodicHead ell t * covarianceRemainingSquarefree ell t = t := by
  unfold covariancePeriodicHead covarianceRemainingSquarefree
  rw [mul_assoc, Nat.mul_div_cancel' (covarianceMovedSquarefree_dvd ell t).1]
  exact powerful_index_decomposition ht

theorem covariancePeriodicHead_dvd (ell : ℕ) {t : ℕ} (ht : 0 < t) :
    covariancePeriodicHead ell t ∣ t :=
  ⟨covarianceRemainingSquarefree ell t, (covariance_head_tail_product ell ht).symm⟩

theorem covariance_head_coprime_remaining (ell : ℕ) {t : ℕ} (ht : 0 < t) :
    (covariancePeriodicHead ell t).Coprime (covarianceRemainingSquarefree ell t) := by
  apply Nat.Coprime.mul_left
  · exact (coefficient_head_coprime_squarefreePart ht).of_dvd_right
      (covarianceRemainingSquarefree_dvd ell t)
  · exact ((covarianceRemainingSquarefree_coprime_ell ell t).of_dvd_right
      (covarianceMovedSquarefree_dvd ell t).2).symm

/-- Multiplication into a head with no squarefree part creates squarefree
primes only among the newly moved factors. -/
theorem squarefreePart_mul_dvd_right_of_head {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hhead : squarefreePart h = 1) : squarefreePart (h * k) ∣ k := by
  apply (Nat.factorization_le_iff_dvd (squarefreePart_pos (h * k)).ne' hk.ne').mp
  intro p
  rw [squarefreePart, primeFactorPart_factorization]
  split_ifs with hp
  · have hno : h.factorization p ≠ 1 := by
      intro he
      have hzero : (squarefreePart h).factorization p = 0 := by simp only [hhead, Nat.factorization_one, Finsupp.zero_apply]
      rw [squarefreePart, primeFactorPart_factorization] at hzero
      simp [hp.1, hp.2.1, he] at hzero
    have hsum : h.factorization p + k.factorization p = 1 := by
      simpa only [Nat.factorization_mul hh.ne' hk.ne', Finsupp.add_apply] using hp.2.2
    rw [hp.2.2]
    omega
  · exact Nat.zero_le _

theorem covariancePeriodicHead_squarefreePart_dvd (ell t : ℕ) :
    squarefreePart (covariancePeriodicHead ell t) ∣ ell :=
  (squarefreePart_mul_dvd_right_of_head
    (mul_pos (smallPrimePart_pos t) (powerfulPart_pos t))
    (covarianceMovedSquarefree_pos ell t) (squarefreePart_head_eq_one t)).trans
      (covarianceMovedSquarefree_dvd ell t).2

theorem covarianceRemainingSquarefree_eq_one_iff (ell t : ℕ) :
    covarianceRemainingSquarefree ell t = 1 ↔ squarefreePart t ∣ ell := by
  constructor
  · intro hr
    have he : covarianceMovedSquarefree ell t = squarefreePart t := by
      have h := Nat.mul_div_cancel' (covarianceMovedSquarefree_dvd ell t).1
      change covarianceMovedSquarefree ell t * covarianceRemainingSquarefree ell t = squarefreePart t at h
      simpa only [hr, mul_one] using h
    rw [← he]
    exact (covarianceMovedSquarefree_dvd ell t).2
  · intro hr
    unfold covarianceRemainingSquarefree covarianceMovedSquarefree
    rw [Nat.gcd_eq_left hr, Nat.div_self (squarefreePart_pos t)]

theorem covarianceRemainingSquarefree_gt_one_iff (ell t : ℕ) :
    1 < covarianceRemainingSquarefree ell t ↔ ¬ squarefreePart t ∣ ell := by
  have hp := covarianceRemainingSquarefree_pos ell t
  rw [← covarianceRemainingSquarefree_eq_one_iff]
  omega

/-- The actual central pair allocation for the new coprime head and tail. -/
theorem covariance_pair_recover_mem (ell : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    coefficientPairRecover (covariancePeriodicHead ell (m * n))
        (covarianceRemainingSquarefree ell (m * n)) (m, n) ∈
      (covariancePeriodicHead ell (m * n)).divisorsAntidiagonal.product
        (covarianceRemainingSquarefree ell (m * n)).divisorsAntidiagonal := by
  apply coefficientPairRecover_mem (covariance_head_coprime_remaining ell (mul_pos hm hn))
  rw [covariance_head_tail_product ell (mul_pos hm hn)]
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (mul_pos hm hn).ne'⟩

theorem covariance_pair_recover_product (ell : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    coefficientPairProduct (coefficientPairRecover (covariancePeriodicHead ell (m * n))
      (covarianceRemainingSquarefree ell (m * n)) (m, n)) = (m, n) := by
  apply coefficientPairProduct_recover (covariance_head_coprime_remaining ell (mul_pos hm hn))
  rw [covariance_head_tail_product ell (mul_pos hm hn)]
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (mul_pos hm hn).ne'⟩

#print axioms covarianceMovedSquarefree
#print axioms covarianceRemainingSquarefree
#print axioms covariancePeriodicHead
#print axioms covarianceMovedSquarefree_pos
#print axioms covarianceMovedSquarefree_dvd
#print axioms covarianceRemainingSquarefree_pos
#print axioms covarianceRemainingSquarefree_dvd
#print axioms covarianceRemainingSquarefree_squarefree
#print axioms covarianceRemainingSquarefree_coprime_ell
#print axioms covarianceRemainingSquarefree_coprime_six
#print axioms covariancePeriodicHead_pos
#print axioms covariance_head_tail_product
#print axioms covariancePeriodicHead_dvd
#print axioms covariance_head_coprime_remaining
#print axioms squarefreePart_mul_dvd_right_of_head
#print axioms covariancePeriodicHead_squarefreePart_dvd
#print axioms covarianceRemainingSquarefree_eq_one_iff
#print axioms covarianceRemainingSquarefree_gt_one_iff
#print axioms covariance_pair_recover_mem
#print axioms covariance_pair_recover_product

end EllipticFirstMoment
