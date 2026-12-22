import EllipticFirstMoment.PolynomialHeadContribution

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! Exact outer reindexing by the actual head and squarefree tail.
The inverse is multiplication, with its canonical-part identities proved
from prime factorizations. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem head_factorization_ne_one {h p : ℕ} (hh : squarefreePart h = 1)
    (h2 : p ≠ 2) (h3 : p ≠ 3) : h.factorization p ≠ 1 := by
  intro he
  have hf := congrArg (fun n : ℕ => n.factorization p) hh
  simp only [squarefreePart, primeFactorPart_factorization,
    Nat.factorization_one, Finsupp.zero_apply] at hf
  simp [h2, h3, he] at hf

theorem squarefreePart_head_mul_tail {h r : ℕ} (hh : 0 < h)
    (hhead : squarefreePart h = 1) (hr : Squarefree r) (hr6 : r.Coprime 6)
    (hc : h.Coprime r) : squarefreePart (h * r) = r := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  apply (Nat.Squarefree.ext_iff (squarefreePart_squarefree _) hr).mpr
  intro p hp
  rw [show squarefreePart (h * r) =
    primeFactorPart (fun q => q ≠ 2 ∧ q ≠ 3 ∧ (h * r).factorization q = 1) (h * r) from rfl,
    primeFactorPart_prime_dvd (mul_pos hh hr0) hp]
  constructor
  · rintro ⟨⟨h2, h3, he⟩, hpd⟩
    rcases hp.dvd_mul.mp hpd with hph | hpr
    · have hnot : ¬ p ∣ r := by
        intro hpr
        have hd := Nat.dvd_gcd hph hpr
        rw [hc.gcd_eq_one] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
      rw [Nat.factorization_mul_apply_of_coprime hc,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero] at he
      exact False.elim (head_factorization_ne_one hhead h2 h3 he)
    · exact hpr
  · intro hpr
    have hp6 : ¬ p ∣ 6 := by
      intro hp6
      have hd := Nat.dvd_gcd hpr hp6
      rw [hr6.gcd_eq_one] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    have h2 : p ≠ 2 := by rintro rfl; exact hp6 (by norm_num)
    have h3 : p ≠ 3 := by rintro rfl; exact hp6 (by norm_num)
    have hnot : ¬ p ∣ h := by
      intro hph
      have hd := Nat.dvd_gcd hph hpr
      rw [hc.gcd_eq_one] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    refine ⟨⟨h2, h3, ?_⟩, dvd_mul_of_dvd_right hpr h⟩
    rw [Nat.factorization_mul_apply_of_coprime hc,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
    exact Nat.factorization_eq_one_of_squarefree hr hp hpr

theorem coefficient_head_head_mul_tail {h r : ℕ} (hh : 0 < h)
    (hhead : squarefreePart h = 1) (hr : Squarefree r) (hr6 : r.Coprime 6)
    (hc : h.Coprime r) :
    smallPrimePart (h * r) * powerfulPart (h * r) = h := by
  have hr0 := Nat.pos_of_ne_zero hr.ne_zero
  have he := powerful_index_decomposition (mul_pos hh hr0)
  rw [squarefreePart_head_mul_tail hh hhead hr hr6 hc] at he
  exact Nat.eq_of_mul_eq_mul_right hr0 he

noncomputable def actualHeadTail (n : ℕ) : ℕ × ℕ :=
  (smallPrimePart n * powerfulPart n, squarefreePart n)

noncomputable def headTailPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 K).product (Finset.Icc 1 K)).filter (fun z =>
    squarefreePart z.1 = 1 ∧ Squarefree z.2 ∧ z.2.Coprime 6 ∧
      z.1.Coprime z.2 ∧ z.1 * z.2 ≤ K)

theorem actualHeadTail_mem {K n : ℕ} (hn : n ∈ Finset.Icc 1 K) :
    actualHeadTail n ∈ headTailPairs K := by
  obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < n := by omega
  have he := powerful_index_decomposition hn0
  have hh0 := mul_pos (smallPrimePart_pos n) (powerfulPart_pos n)
  have hr0 := squarefreePart_pos n
  have hhN : smallPrimePart n * powerfulPart n ≤ n :=
    Nat.le_of_dvd hn0 ⟨squarefreePart n, he.symm⟩
  have hrN : squarefreePart n ≤ n :=
    Nat.le_of_dvd hn0 ⟨smallPrimePart n * powerfulPart n,
      he.symm.trans (mul_comm _ _)⟩
  change (smallPrimePart n * powerfulPart n, squarefreePart n) ∈ headTailPairs K
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hh0, hhN.trans hnK⟩,
      Finset.mem_Icc.mpr ⟨hr0, hrN.trans hnK⟩⟩, ?_⟩
  exact ⟨squarefreePart_head_eq_one n, squarefreePart_squarefree n,
    squarefreePart_coprime_six hn0, coefficient_head_coprime_squarefreePart hn0,
    he.symm ▸ hnK⟩

theorem actualHeadTail_product {K : ℕ} {z : ℕ × ℕ} (hz : z ∈ headTailPairs K) :
    actualHeadTail (z.1 * z.2) = z := by
  obtain ⟨hbox, hhead, hr, hr6, hc, hprod⟩ := Finset.mem_filter.mp hz
  have hh : 0 < z.1 := by
    have := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox).1).1
    omega
  apply Prod.ext
  · exact coefficient_head_head_mul_tail hh hhead hr hr6 hc
  · exact squarefreePart_head_mul_tail hh hhead hr hr6 hc

theorem sum_by_actual_head_tail {R : Type*} [AddCommMonoid R]
    (K : ℕ) (F : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 K, F n) =
      ∑ z ∈ headTailPairs K, F (z.1 * z.2) := by
  apply Finset.sum_nbij actualHeadTail
  · exact fun n hn => actualHeadTail_mem hn
  · intro n hn m hm he
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have he' := congrArg (fun z : ℕ × ℕ => z.1 * z.2) he
    simpa only [actualHeadTail, powerful_index_decomposition hn0,
      powerful_index_decomposition hm0] using he'
  · intro z hz
    obtain ⟨hbox, hconditions⟩ := Finset.mem_filter.mp hz
    obtain ⟨hhI, hrI⟩ := Finset.mem_product.mp hbox
    have hh : 0 < z.1 := by have := (Finset.mem_Icc.mp hhI).1; omega
    have hr : 0 < z.2 := by have := (Finset.mem_Icc.mp hrI).1; omega
    refine ⟨z.1 * z.2, Finset.mem_Icc.mpr ⟨by nlinarith, hconditions.2.2.2.2⟩,
      actualHeadTail_product hz⟩
  · intro n hn
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact congrArg F (powerful_index_decomposition hn0).symm

theorem sum_headTailPairs {R : Type*} [AddCommMonoid R]
    (K : ℕ) (F : ℕ × ℕ → R) :
    (∑ z ∈ headTailPairs K, F z) =
      ∑ h ∈ (Finset.Icc 1 K).filter (fun h => squarefreePart h = 1),
        ∑ r ∈ (Finset.Icc 1 K).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
          h.Coprime r ∧ h * r ≤ K), F (h, r) := by
  simp only [headTailPairs, Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hhead : squarefreePart h = 1
  · simp only [hhead, true_and, ite_true]
  · simp only [hhead, false_and, ite_false, Finset.sum_const_zero]

/-- The square is now grouped with one fixed period and head allocation
throughout each inner squarefree sum. Both original cutoffs remain in b_r. -/
theorem formalWeightedPolynomial_square_eq_head_tail (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ r ∈ (Finset.Icc 1 (N ^ 2)).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
          h.Coprime r ∧ h * r ≤ N ^ 2),
          ∑ z ∈ h.divisorsAntidiagonal,
            ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
              formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
                (b : ZMod (formalCoefficientPeriodNat h)) *
                  (allocatedSquarefreeCoefficient N α z r *
                    (formalCoefficientModel a b r : ℂ) /
                      (Real.sqrt r : ℂ)) := by
  rw [formalWeightedPolynomial_norm_sq_eq_product_sum]
  change (∑ k ∈ Finset.Icc 1 (N ^ 2), formalPolynomialProductBlock a b N α k) = _
  rw [sum_by_actual_head_tail, sum_headTailPairs]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hrI, hrs, hr6, hcr, hcut⟩ := Finset.mem_filter.mp hr
  letI : NeZero r := ⟨hrs.ne_zero⟩
  rw [formalCoefficientModel_squarefree_eq_jacobiCubic a b r hrs hr6]
  exact polynomial_product_index_allocation a b N α hcr hrs hr6

theorem formalWeightedPolynomial_square_eq_fixed_head_sum (a b : ℤ)
    (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ z ∈ h.divisorsAntidiagonal,
          ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
            formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
              (b : ZMod (formalCoefficientPeriodNat h)) *
                (∑ r ∈ (Finset.Icc 1 (N ^ 2)).filter (fun r => Squarefree r ∧
                  r.Coprime 6 ∧ h.Coprime r ∧ h * r ≤ N ^ 2),
                  allocatedSquarefreeCoefficient N α z r *
                    (formalCoefficientModel a b r : ℂ) /
                      (Real.sqrt r : ℂ)) := by
  rw [formalWeightedPolynomial_square_eq_head_tail]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mul_sum]

#print axioms head_factorization_ne_one
#print axioms squarefreePart_head_mul_tail
#print axioms coefficient_head_head_mul_tail
#print axioms actualHeadTail
#print axioms headTailPairs
#print axioms actualHeadTail_mem
#print axioms actualHeadTail_product
#print axioms sum_by_actual_head_tail
#print axioms sum_headTailPairs
#print axioms formalWeightedPolynomial_square_eq_head_tail
#print axioms formalWeightedPolynomial_square_eq_fixed_head_sum

end EllipticFirstMoment
