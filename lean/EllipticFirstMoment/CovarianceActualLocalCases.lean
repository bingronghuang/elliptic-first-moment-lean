import EllipticFirstMoment.ActualCovarianceCompleteAverage

set_option autoImplicit false

/-! Identification of the actual high-prime averages with the three
local cases in the covariance proof, and the forced index zeros at the
common twist primes. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

noncomputable def covarianceActualPrimeAverage (p : ℕ) [Fact p.Prime]
    (q g : ℕ) (e : ℕ × ℕ) : ℝ :=
  (∑ a : ZMod p, ∑ b : ZMod p,
    covarianceHighResidueWeight ⟨p, Fact.out⟩ q g a b *
      covariancePrimePairCoefficient ⟨p, Fact.out⟩ e a b) / (p : ℝ) ^ 2

theorem covarianceActualPrimeAverage_unramified (q g : ℕ) (e : ℕ × ℕ)
    (hq : ¬ p ∣ q) (hg : ¬ p ∣ g) :
    covarianceActualPrimeAverage p q g e =
      covarianceLocalAverage p (fun _ _ => 1) e.1 e.2 := by
  rw [covarianceLocalAverage_eq_primeCubicCoeff]
  simp only [covarianceActualPrimeAverage, covarianceHighResidueWeight,
    covariancePrimePairCoefficient, if_neg hq, if_neg hg, one_mul, Int.cast_one]

theorem covarianceActualPrimeAverage_ramified (q g : ℕ) (e : ℕ × ℕ)
    (hq : p ∣ q) (hg : ¬ p ∣ g) :
    covarianceActualPrimeAverage p q g e =
      covarianceLocalAverage p (covarianceDiscriminantWeight p) e.1 e.2 := by
  rw [covarianceLocalAverage_eq_primeCubicCoeff]
  simp only [covarianceActualPrimeAverage, covarianceHighResidueWeight,
    covariancePrimePairCoefficient, if_pos hq, if_neg hg, mul_one]

theorem covarianceActualPrimeAverage_common_zero_zero (q g : ℕ)
    (hq : ¬ p ∣ q) (hg : p ∣ g) :
    covarianceActualPrimeAverage p q g (0, 0) =
      (∑ a : ZMod p, ∑ b : ZMod p, (cubicGood a b : ℝ)) / (p : ℝ) ^ 2 := by
  simp only [covarianceActualPrimeAverage, covarianceHighResidueWeight,
    covariancePrimePairCoefficient, if_neg hq, if_pos hg, one_mul,
    primeCubicCoeff_zero, mul_one]

theorem covarianceActualPrimeAverage_common_zero_zero_nonneg (q g : ℕ)
    (hq : ¬ p ∣ q) (hg : p ∣ g) :
    0 ≤ covarianceActualPrimeAverage p q g (0, 0) := by
  rw [covarianceActualPrimeAverage_common_zero_zero q g hq hg]
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    unfold cubicGood
    split_ifs <;> norm_num
  · positivity

theorem covarianceActualPrimeAverage_common_zero_zero_le_one (q g : ℕ)
    (hq : ¬ p ∣ q) (hg : p ∣ g) :
    covarianceActualPrimeAverage p q g (0, 0) ≤ 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [covarianceActualPrimeAverage_common_zero_zero q g hq hg]
  apply (div_le_one (pow_pos hp0 2)).mpr
  calc
    _ ≤ ∑ _a : ZMod p, ∑ _b : ZMod p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      unfold cubicGood
      split_ifs <;> norm_num
    _ = _ := by simp [ZMod.card]; ring

theorem covarianceActualPrimeAverage_ramified_odd (hp : 3 < p)
    (q g : ℕ) (e : ℕ × ℕ) (hq : p ∣ q) (hg : ¬ p ∣ g)
    (he : Odd (e.1 + e.2)) : covarianceActualPrimeAverage p q g e = 0 := by
  rw [covarianceActualPrimeAverage_ramified q g e hq hg]
  exact covarianceLocalAverage_odd (by omega) _
    (fun u hu a b => covarianceDiscriminantWeight_twist a b hu) he

theorem covarianceActualPrimeAverage_ramified_zero_zero (hp : 3 < p)
    (q g : ℕ) (hq : p ∣ q) (hg : ¬ p ∣ g) :
    covarianceActualPrimeAverage p q g (0, 0) = 0 := by
  rw [covarianceActualPrimeAverage_ramified q g (0, 0) hq hg]
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    omega
  exact covarianceDiscriminantAverage_zero_zero hF h2 h3

theorem covarianceActualPrimeAverage_ramified_degree_lt_two (hp : 3 < p)
    (q g : ℕ) (e : ℕ × ℕ) (hq : p ∣ q) (hg : ¬ p ∣ g)
    (he : e.1 + e.2 < 2) : covarianceActualPrimeAverage p q g e = 0 := by
  by_cases hz : e.1 + e.2 = 0
  · have he0 : e = (0, 0) := Prod.ext (by omega) (by omega)
    rw [he0]
    exact covarianceActualPrimeAverage_ramified_zero_zero hp q g hq hg
  · have ho : Odd (e.1 + e.2) := by
      have hsum : e.1 + e.2 = 1 := by omega
      simp [hsum]
    exact covarianceActualPrimeAverage_ramified_odd hp q g e hq hg ho

theorem covarianceActualPrimeAverage_ramified_degree_ge_two (hp : 3 < p)
    (q g : ℕ) (e : ℕ × ℕ) (hq : p ∣ q) (hg : ¬ p ∣ g)
    (he : covarianceActualPrimeAverage p q g e ≠ 0) : 2 ≤ e.1 + e.2 := by
  by_contra h
  exact he (covarianceActualPrimeAverage_ramified_degree_lt_two hp q g e hq hg (by omega))

theorem covariance_common_twist_indices_zero {d₁ d₂ m n : ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hp : p ∣ d₁.gcd d₂)
    (hχ₁ : jacobiSym (m : ℤ) d₁ ≠ 0) (hχ₂ : jacobiSym (n : ℤ) d₂ ≠ 0) :
    m.factorization p = 0 ∧ n.factorization p = 0 := by
  exact ⟨covariance_twist_index_factorization_zero hd₁ Fact.out
      (hp.trans (Nat.gcd_dvd_left d₁ d₂)) hχ₁,
    covariance_twist_index_factorization_zero hd₂ Fact.out
      (hp.trans (Nat.gcd_dvd_right d₁ d₂)) hχ₂⟩

/-- A nonzero actual complete average forces the square of every
ramified prime into the product of the two coefficient indices. -/
theorem covariance_actual_complete_nonzero_requires_q_square {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hqg : q.Coprime g) (S : Finset ℕ)
    (hpS : ∀ p ∈ S, p.Prime) (hp3 : ∀ p ∈ S, 3 < p)
    (hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S)
    (hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S)
    (hqS : q.primeFactors ⊆ S) (hgS : g.primeFactors ⊆ S)
    (havg : covarianceActualCompleteAverage S hpS m n q g ≠ 0) : q ^ 2 ∣ m * n := by
  rw [covariance_actual_complete_average_eq hm hn hq hg S hpS hp3 hmS hnS hqS hgS] at havg
  have hprod := (mul_ne_zero_iff.mp havg).2
  have hdegree (r : ℕ) (hr : r ∈ q.primeFactors) :
      2 ≤ m.factorization r + n.factorization r := by
    have hrp := Nat.prime_of_mem_primeFactors hr
    letI : Fact r.Prime := ⟨hrp⟩
    have hrS := hqS hr
    have hrq := Nat.dvd_of_mem_primeFactors hr
    have hrg : ¬ r ∣ g := by
      intro hd
      have hdg := Nat.dvd_gcd hrq hd
      rw [hqg.gcd_eq_one] at hdg
      exact hrp.ne_one (Nat.dvd_one.mp hdg)
    have hlocal := Finset.prod_ne_zero_iff.mp hprod ⟨r, hrS⟩ (Finset.mem_univ _)
    change covarianceActualPrimeAverage r q g (m.factorization r, n.factorization r) ≠ 0 at hlocal
    exact covarianceActualPrimeAverage_ramified_degree_ge_two (hp3 r hrS)
      q g _ hrq hrg hlocal
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero) (mul_ne_zero hm hn)).mp
  intro r
  rw [Nat.factorization_pow, Nat.factorization_mul hm hn]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply]
  by_cases hr : r ∈ q.primeFactors
  · rw [Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr), mul_one]
    exact hdegree r hr
  · have hzero : q.factorization r = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hr
    simp only [hzero, mul_zero, Nat.zero_le]

#print axioms covarianceActualPrimeAverage
#print axioms covarianceActualPrimeAverage_unramified
#print axioms covarianceActualPrimeAverage_ramified
#print axioms covarianceActualPrimeAverage_common_zero_zero
#print axioms covarianceActualPrimeAverage_common_zero_zero_nonneg
#print axioms covarianceActualPrimeAverage_common_zero_zero_le_one
#print axioms covarianceActualPrimeAverage_ramified_odd
#print axioms covarianceActualPrimeAverage_ramified_zero_zero
#print axioms covarianceActualPrimeAverage_ramified_degree_lt_two
#print axioms covarianceActualPrimeAverage_ramified_degree_ge_two
#print axioms covariance_common_twist_indices_zero
#print axioms covariance_actual_complete_nonzero_requires_q_square

end EllipticFirstMoment
