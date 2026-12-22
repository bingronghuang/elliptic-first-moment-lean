import EllipticFirstMoment.LongHeadPolynomialBlock

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# All squarefree-tail lengths in the actual long first polynomial

The seven positive P powers in the improved periodic estimate are
summed over the exact sharp partition 2^j<r<=2^(j+1). The original
cutoff and model-independent coefficient phases are unchanged.
The endpoint keeps the actual head h and the length N/h, ready for
the powerful head/tail sums. No logarithmic loss is introduced.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

private theorem seven_power_sum_bound (e : Fin 7 → ℝ) (he : ∀ i, 0 < e i) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : Finset ℕ, ∀ L : ℝ, 0 < L →
      (∀ j ∈ T, (2 : ℝ) ^ j ≤ L) → ∀ v : Fin 7 → ℝ, (∀ i, 0 ≤ v i) →
      (∑ j ∈ T, ∑ i : Fin 7, v i * ((2 : ℝ) ^ j) ^ (e i)) ≤
        C * (∑ i : Fin 7, v i * L ^ (e i)) := by
  choose C hC hsum using fun i : Fin 7 => PolynomialDyadic.power_sum_bound (he i)
  let C₀ := ∑ i : Fin 7, C i
  have hle (i : Fin 7) : C i ≤ C₀ := Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  refine ⟨C₀, (hC 0).trans_le (hle 0), ?_⟩
  intro T L hL hT v hv
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  calc
    _ ≤ v i * (C i * L ^ (e i)) := mul_le_mul_of_nonneg_left (hsum i T L hL hT) (hv i)
    _ ≤ v i * (C₀ * L ^ (e i)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hle i) (Real.rpow_nonneg hL.le _)) (hv i)
    _ = _ := by ring

theorem rawLongPeriodicError_dyadic_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 ≤ η → ∀ c Y L J : ℝ,
      0 < c → 0 < Y → 0 < L → 0 < J → ∀ T : Finset ℕ,
      (∀ j ∈ T, (2 : ℝ) ^ j ≤ L) →
      (∑ j ∈ T, (c * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J) ≤
        C * (c * Y * L) ^ η * rawLongPeriodicError c Y L J := by
  let e : Fin 7 → ℝ := ![2, 1 / 2, 1, 3 / 2, 3 / 8, 7 / 8, 1 / 2]
  have he (i : Fin 7) : 0 < e i := by fin_cases i <;> norm_num [e]
  obtain ⟨C, hC, hsum⟩ := seven_power_sum_bound e he
  refine ⟨C, hC, ?_⟩
  intro η hη c Y L J hc hY hL hJ T hT
  let v : Fin 7 → ℝ := ![
    Real.sqrt J * c ^ 7 / Y ^ (17 / 12 : ℝ),
    Real.sqrt J * c ^ 3 / Y ^ (5 / 12 : ℝ),
    c ^ (3 / 2 : ℝ) / (Y ^ (2 / 3 : ℝ) * Real.sqrt J),
    c ^ 3 / (Y ^ (7 / 6 : ℝ) * Real.sqrt J),
    c ^ (23 / 8 : ℝ) / Y ^ (13 / 48 : ℝ),
    c ^ (39 / 8 : ℝ) / Y ^ (37 / 48 : ℝ),
    c / Real.sqrt Y]
  have hv (i : Fin 7) : 0 ≤ v i := by fin_cases i <;> dsimp [v] <;> positivity
  have hshape (P : ℝ) : rawLongPeriodicError c Y P J = ∑ i : Fin 7, v i * P ^ (e i) := by
    simp [rawLongPeriodicError, e, v, Fin.sum_univ_succ, Real.sqrt_eq_rpow]
    <;> ring
  have hpower (j : ℕ) (hj : j ∈ T) : (c * Y * (2 : ℝ) ^ j) ^ η ≤ (c * Y * L) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hT j hj) (mul_pos hc hY).le) hη
  calc
    _ ≤ ∑ j ∈ T, (c * Y * L) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hpower j hj)
        (rawLongPeriodicError_nonneg hc.le hY.le (by positivity) hJ.le))
    _ = (c * Y * L) ^ η * ∑ j ∈ T, ∑ i : Fin 7, v i * ((2 : ℝ) ^ j) ^ (e i) := by
      rw [← Finset.mul_sum]
      simp_rw [hshape]
    _ ≤ (c * Y * L) ^ η * (C * ∑ i : Fin 7, v i * L ^ (e i)) :=
      mul_le_mul_of_nonneg_left (hsum T L hL hT v hv) (by positivity)
    _ = _ := by rw [hshape]; ring

theorem formalHeadPolynomialAverage_long_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y L J : ℝ, 1 ≤ Y → 0 < L → 1 ≤ J → J ≤ Y →
      ∀ h : ℕ, 0 < h → ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := formalCoefficientPeriodNat h
      ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J := by
  obtain ⟨U, C, hC, hblock⟩ := formalHeadPolynomialAverage_long_bound poisson hMS hLS hOLS hH hη
  obtain ⟨B, hB, hsum⟩ := rawLongPeriodicError_dyadic_sum_bound
  refine ⟨U, C * B, mul_pos hC hB, ?_⟩
  intro w Y L J hY hL hJ hJY h hh N α hα R hR hRL
  dsimp only
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hA : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB' : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  let c := formalCoefficientPeriodNat h
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (formalCoefficientPeriodNat_pos h)
  let K := C * ((h.divisors.card : ℝ) / Real.sqrt h) *
    (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hscale (j : ℕ) (hj : j ∈ PolynomialDyadic.scales R) : (2 : ℝ) ^ j ≤ L :=
    PolynomialDyadic.scale_le_of_mem R (fun r hr => (hR r hr).1) hRL hj
  have hpoint (j : ℕ) :
      ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J :=
    hblock w Y ((2 : ℝ) ^ j) J hY (by positivity) hJ hJY h hh N α hα
      (PolynomialDyadic.support R j) (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [formalHeadPolynomialAverage_eq_dyadic hH w _ _ hA hB' N α h R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h (PolynomialDyadic.support R j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        K * ((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (B * ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J) :=
      mul_le_mul_of_nonneg_left
        (hsum η hη.le c Y L J hc hY0 hL (zero_lt_one.trans_le hJ) (PolynomialDyadic.scales R) hscale) hK
    _ = _ := by dsimp only [K, c]; ring

theorem formalHeadPolynomialAverage_long_full_tail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J : ℝ, 1 ≤ Y → 1 ≤ J → J ≤ Y →
      ∀ h N : ℕ, 0 < h → 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      let c := formalCoefficientPeriodNat h
      let L := (N : ℝ) / (h : ℝ)
      ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h
          (polynomialNontrivialTails N h)‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J := by
  obtain ⟨U, C, hC, hbound⟩ := formalHeadPolynomialAverage_long_all_lengths_bound poisson hMS hLS hOLS hH hη
  refine ⟨U, C, hC, ?_⟩
  intro w Y J hY hJ hJY h N hh hN α hα
  exact hbound w Y ((N : ℝ) / (h : ℝ)) J hY (by positivity) hJ hJY h hh N α hα
    (polynomialNontrivialTails N h) (fun r hr => polynomialNontrivialTails_conditions N h hr)
    (fun r hr => polynomialNontrivialTails_length N hh hr)

#print axioms rawLongPeriodicError_dyadic_sum_bound
#print axioms formalHeadPolynomialAverage_long_all_lengths_bound
#print axioms formalHeadPolynomialAverage_long_full_tail_bound

end EllipticFirstMoment
