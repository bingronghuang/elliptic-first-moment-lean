import EllipticFirstMoment.HeadPowerfulSeries
import EllipticFirstMoment.PolynomialSquareReindex
import EllipticFirstMoment.DivisorGrowth

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The full index mass in the powerful covariance branch

Both original cutoffs are retained until the positive divisor majorant is
taken. The product index is then decomposed as t = (k₀s)r, with r dividing
ell. The injective map t ↦ (r,k₀s) costs only the number of divisors of ell.
The actual powerful-head series bounds the remaining radical weight.

This file proves the complete double-index mass needed for the c and c²
terms in periodic completion. It does not assume this mass estimate, any
covariance estimate, or a small-power divisor bound. All of those used
here are proved in the imported arithmetic modules. Source awaiting
root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The radical weight occurring in the exact small completion period. -/
noncomputable def covariancePowerfulIndexWeight (u : ℝ) (t : ℕ) : ℝ :=
  (((∏ p ∈ (powerfulPart t).primeFactors, p : ℕ) : ℝ)) ^ u / Real.sqrt t

theorem covariancePowerfulIndexWeight_nonneg (u : ℝ) (t : ℕ) :
    0 ≤ covariancePowerfulIndexWeight u t := by
  unfold covariancePowerfulIndexWeight
  positivity

/-- Removing the squarefree part can only increase this positive weight. -/
theorem covariancePowerfulIndexWeight_le_head {u : ℝ} (hu : 0 ≤ u)
    {t : ℕ} (ht : 0 < t) :
    covariancePowerfulIndexWeight u t ≤
      powerfulWeight u (1 / 2) (smallPrimePart t * powerfulPart t) := by
  let h := smallPrimePart t * powerfulPart t
  have hh : 0 < h := mul_pos (smallPrimePart_pos t) (powerfulPart_pos t)
  have hhdiv : h ∣ t := ⟨squarefreePart t, (powerful_index_decomposition ht).symm⟩
  have hht : h ≤ t := Nat.le_of_dvd ht hhdiv
  have hrad : (∏ p ∈ (powerfulPart t).primeFactors, p) ≤ ∏ p ∈ h.primeFactors, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Nat.primeFactors_mono (dvd_mul_left (powerfulPart t) (smallPrimePart t)) hh.ne')
  have hradR : (((∏ p ∈ (powerfulPart t).primeFactors, p : ℕ) : ℝ)) ≤
      (((∏ p ∈ h.primeFactors, p : ℕ) : ℝ)) := by exact_mod_cast hrad
  have hsqrt : (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (h : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hh) (by exact_mod_cast hht) (by norm_num)
  have hinv : (Real.sqrt (t : ℝ))⁻¹ = (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg t), ← Real.sqrt_eq_rpow]
  unfold covariancePowerfulIndexWeight powerfulWeight
  rw [div_eq_mul_inv, hinv]
  exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR hu) hsqrt
    (Real.rpow_nonneg (Nat.cast_nonneg t) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact decomposition makes the head and squarefree coordinates injective. -/
theorem covariance_head_coordinates_injective {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (he : (squarefreePart a, smallPrimePart a * powerfulPart a) =
      (squarefreePart b, smallPrimePart b * powerfulPart b)) : a = b := by
  have hr : squarefreePart a = squarefreePart b := congrArg Prod.fst he
  have hh : smallPrimePart a * powerfulPart a = smallPrimePart b * powerfulPart b :=
    congrArg Prod.snd he
  calc
    a = (smallPrimePart a * powerfulPart a) * squarefreePart a :=
      (powerful_index_decomposition ha).symm
    _ = (smallPrimePart b * powerfulPart b) * squarefreePart b := by rw [hr, hh]
    _ = b := powerful_index_decomposition hb

/-- The squarefree coordinates contribute precisely a divisor count of ell.
There is no extra ell-power in the powerful-head series. -/
theorem covariance_head_radical_mass_bound {u δ : ℝ}
    (hu : 0 ≤ u) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell M : ℕ, 0 < ell → 0 < M →
      (∑ t ∈ (Finset.Icc 1 M).filter (fun t => squarefreePart t ∣ ell),
        covariancePowerfulIndexWeight u t) ≤
          C * (ell.divisors.card : ℝ) * (M : ℝ) ^ (u / 2 + δ) := by
  obtain ⟨C, hC, hbound⟩ := headWeight_divisor_head_bound 0
    (u := u) (v := 1 / 2) (δ := u / 2 + δ) hu (by linarith) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro ell M hell hM
  let S := (Finset.Icc 1 M).filter (fun t => squarefreePart t ∣ ell)
  let T := (Finset.Icc 1 M).filter (fun h => squarefreePart h = 1)
  let f : ℕ → ℕ × ℕ := fun t => (squarefreePart t, smallPrimePart t * powerfulPart t)
  have hS (t : ℕ) (ht : t ∈ S) : 0 < t ∧ t ≤ M ∧ squarefreePart t ∣ ell := by
    obtain ⟨htI, htell⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht0, htM⟩ := Finset.mem_Icc.mp htI
    exact ⟨by omega, htM, htell⟩
  have hsub : S.image f ⊆ ell.divisors.product T := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have ht0 := (hS t ht).1
    have hh : 0 < smallPrimePart t * powerfulPart t :=
      mul_pos (smallPrimePart_pos t) (powerfulPart_pos t)
    have hht : smallPrimePart t * powerfulPart t ≤ t := Nat.le_of_dvd ht0
      ⟨squarefreePart t, (powerful_index_decomposition ht0).symm⟩
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨(hS t ht).2.2, hell.ne'⟩
    · change smallPrimePart t * powerfulPart t ∈ T
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_iff.mpr hh, hht.trans (hS t ht).2.1⟩,
        squarefreePart_head_eq_one t⟩
  have hT (h : ℕ) (hh : h ∈ T) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ M := by
    obtain ⟨hI, hhead⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh0, hhM⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega, hhead, by exact_mod_cast hhM⟩
  have hB : (∑ h ∈ T, powerfulWeight u (1 / 2) h) ≤
      C * (M : ℝ) ^ (u / 2 + δ) := by
    simpa only [pow_zero, one_mul] using hbound M (Nat.cast_pos.mpr hM) T hT
  calc
    _ ≤ ∑ t ∈ S, powerfulWeight u (1 / 2) (f t).2 :=
      Finset.sum_le_sum (fun t ht => covariancePowerfulIndexWeight_le_head hu (hS t ht).1)
    _ = ∑ z ∈ S.image f, powerfulWeight u (1 / 2) z.2 := by
      rw [Finset.sum_image]
      intro a ha b hb he
      exact covariance_head_coordinates_injective (hS a ha).1 (hS b hb).1 he
    _ ≤ ∑ z ∈ ell.divisors.product T, powerfulWeight u (1 / 2) z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun z _ _ => powerfulWeight_nonneg u (1 / 2) z.2)
    _ = (ell.divisors.card : ℝ) * ∑ h ∈ T, powerfulWeight u (1 / 2) h := by
      simp only [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ell.divisors.card : ℝ) * (C * (M : ℝ) ^ (u / 2 + δ)) :=
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Positive majorization after the exact product reindexing.
The two coefficient bounds cost two divisors and the allocations a third. -/
theorem covariance_head_pair_mass_le_product_mass (u : ℝ) (ell N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if squarefreePart (m * n) ∣ ell then
        (m.divisors.card : ℝ) * (n.divisors.card : ℝ) *
          covariancePowerfulIndexWeight u (m * n) else 0) ≤
      ∑ t ∈ (Finset.Icc 1 (N ^ 2)).filter (fun t => squarefreePart t ∣ ell),
        (t.divisors.card : ℝ) ^ 3 * covariancePowerfulIndexWeight u t := by
  rw [sum_pair_box_by_product N (fun z =>
    if squarefreePart (z.1 * z.2) ∣ ell then
      (z.1.divisors.card : ℝ) * (z.2.divisors.card : ℝ) *
        covariancePowerfulIndexWeight u (z.1 * z.2) else 0), Finset.sum_filter]
  apply Finset.sum_le_sum
  intro t ht
  have ht0 : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
  by_cases hhead : squarefreePart t ∣ ell
  · rw [if_pos hhead]
    calc
      _ ≤ ∑ _z ∈ t.divisorsAntidiagonal,
          (t.divisors.card : ℝ) ^ 2 * covariancePowerfulIndexWeight u t := by
        apply Finset.sum_le_sum
        intro z hz
        have hzt := (Nat.mem_divisorsAntidiagonal.mp hz).1
        have hm : (z.1.divisors.card : ℝ) ≤ t.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd ht0.ne'
            (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)))
        have hn : (z.2.divisors.card : ℝ) ≤ t.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd ht0.ne'
            (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
        rw [hzt, if_pos hhead]
        split_ifs
        · exact mul_le_mul_of_nonneg_right
            (by simpa only [pow_two] using mul_le_mul hm hn (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (covariancePowerfulIndexWeight_nonneg u t)
        · exact mul_nonneg (sq_nonneg _) (covariancePowerfulIndexWeight_nonneg u t)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, divisor_pair_allocation_card]
        ring
  · rw [if_neg hhead]
    have hz : ∀ z ∈ t.divisorsAntidiagonal,
        (if z.1 ≤ N ∧ z.2 ≤ N then
          if squarefreePart (z.1 * z.2) ∣ ell then
            (z.1.divisors.card : ℝ) * (z.2.divisors.card : ℝ) *
              covariancePowerfulIndexWeight u (z.1 * z.2) else 0 else 0) = 0 := by
      intro z hz
      rw [(Nat.mem_divisorsAntidiagonal.mp hz).1, if_neg hhead]
      simp only [ite_self]
    exact le_of_eq (Finset.sum_eq_zero hz)

/-- Full double-index mass, uniform in ell and the cutoff.
The exponents u=1 and u=2 give the c and c² completion costs. -/
theorem covariance_head_pair_mass_bound {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell N : ℕ, 0 < ell → 0 < N →
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if squarefreePart (m * n) ∣ ell then
          (m.divisors.card : ℝ) * (n.divisors.card : ℝ) *
            covariancePowerfulIndexWeight u (m * n) else 0) ≤
          C * (ell : ℝ) ^ η * (N : ℝ) ^ (u + η) := by
  have hδ : 0 < η / 4 := by linarith
  obtain ⟨C₀, hC₀, hτ⟩ := card_divisors_pow_subpolynomial 3 hδ
  obtain ⟨C₁, hC₁, hhead⟩ := covariance_head_radical_mass_bound hu hδ
  obtain ⟨C₂, hC₂, hellbound⟩ := card_divisors_subpolynomial hη
  refine ⟨C₀ * C₁ * C₂, mul_pos (mul_pos hC₀ hC₁) hC₂, ?_⟩
  intro ell N hell hN
  let S := (Finset.Icc 1 (N ^ 2)).filter (fun t => squarefreePart t ∣ ell)
  have hN2 : 0 < N ^ 2 := pow_pos hN _
  have hN2R : 0 < ((N ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hN2
  have hτN (t : ℕ) (ht : t ∈ S) :
      (t.divisors.card : ℝ) ^ 3 ≤ C₀ * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4) := by
    obtain ⟨ht0, htN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
    exact (hτ t (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg t) (by exact_mod_cast htN) hδ.le) hC₀.le)
  have hpow : ((N ^ 2 : ℕ) : ℝ) ^ (η / 4) *
      ((N ^ 2 : ℕ) : ℝ) ^ (u / 2 + η / 4) = (N : ℝ) ^ (u + η) := by
    rw [← Real.rpow_add hN2R, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  calc
    _ ≤ ∑ t ∈ S, (t.divisors.card : ℝ) ^ 3 * covariancePowerfulIndexWeight u t :=
      covariance_head_pair_mass_le_product_mass u ell N
    _ ≤ ∑ t ∈ S, (C₀ * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4)) *
        covariancePowerfulIndexWeight u t :=
      Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right (hτN t ht)
        (covariancePowerfulIndexWeight_nonneg u t))
    _ = (C₀ * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4)) *
        ∑ t ∈ S, covariancePowerfulIndexWeight u t := (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4)) *
        (C₁ * (ell.divisors.card : ℝ) * ((N ^ 2 : ℕ) : ℝ) ^ (u / 2 + η / 4)) :=
      mul_le_mul_of_nonneg_left (hhead ell (N ^ 2) hell hN2) (by positivity)
    _ ≤ (C₀ * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4)) *
        (C₁ * (C₂ * (ell : ℝ) ^ η) * ((N ^ 2 : ℕ) : ℝ) ^ (u / 2 + η / 4)) := by
      gcongr
      exact hellbound ell hell
    _ = (C₀ * C₁ * C₂) * (ell : ℝ) ^ η *
        (((N ^ 2 : ℕ) : ℝ) ^ (η / 4) * ((N ^ 2 : ℕ) : ℝ) ^ (u / 2 + η / 4)) := by ring
    _ = _ := by rw [hpow]

#print axioms covariancePowerfulIndexWeight
#print axioms covariancePowerfulIndexWeight_nonneg
#print axioms covariancePowerfulIndexWeight_le_head
#print axioms covariance_head_coordinates_injective
#print axioms covariance_head_radical_mass_bound
#print axioms covariance_head_pair_mass_le_product_mass
#print axioms covariance_head_pair_mass_bound

end EllipticFirstMoment
