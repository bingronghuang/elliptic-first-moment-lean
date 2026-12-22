import EllipticFirstMoment.LongHeadNormalization
import EllipticFirstMoment.LongPeriodLoss

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual small-head part of the long first polynomial

The left side retains the original lattice averages and their full
nontrivial squarefree tails. The auxiliary period power is removed
using c(h)N/h <= c0 N, and the seven actual head sums are then applied.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem formalHeadPolynomialAverage_long_small_heads_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J S : ℝ,
        1 ≤ Y → 1 ≤ J → J ≤ Y → 0 < S →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      ‖∑ h ∈ H, formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ))
          (Real.sqrt Y) N α h (polynomialNontrivialTails N h)‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (Y * (N : ℝ)) ^ η * S ^ δ * LongHead.terms Y N J S := by
  obtain ⟨U, C₀, hC₀, hblock⟩ :=
    formalHeadPolynomialAverage_long_full_tail_bound poisson hMS hLS hOLS hH hη
  obtain ⟨C₁, hC₁, hsum⟩ := LongHead.error_head_sum_bound 1 hδ
  refine ⟨U, C₀ * C₁ * PolynomialFullHead.periodConstant ^ η,
    mul_pos (mul_pos hC₀ hC₁)
      (Real.rpow_pos_of_pos PolynomialFullHead.periodConstant_pos _), ?_⟩
  intro w Y J S hY hJ hJY hS N hN α hα H hHeads
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let W := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  let a : ℕ → ℝ := fun h => C₀ * W * ((h.divisors.card : ℝ) / Real.sqrt h) *
    rawLongPeriodicError (formalCoefficientPeriodNat h) Y ((N : ℝ) / (h : ℝ)) J
  have ha (h : ℕ) (hh : h ∈ H) : 0 ≤ a h := by
    dsimp only [a]
    exact mul_nonneg (by positivity) (rawLongPeriodicError_nonneg
      (Nat.cast_nonneg _) hY0.le (by positivity) hJ0.le)
  have hf (h : ℕ) (hh : h ∈ H) :
      ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h
          (polynomialNontrivialTails N h)‖ ≤
        a h * ((formalCoefficientPeriodNat h : ℝ) * Y * ((N : ℝ) / (h : ℝ))) ^ η := by
    have hb := hblock w Y J hY hJ hJY h N (hHeads h hh).1 hN α hα
    dsimp only at hb
    convert hb using 1 <;> dsimp only [a, W] <;> ring
  have hsumA : (∑ h ∈ H, a h) = (C₀ * W) *
      ∑ h ∈ H, ((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
        rawLongPeriodicError (formalCoefficientPeriodNat h) Y ((N : ℝ) / (h : ℝ)) J := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    dsimp only [a]
    simp only [pow_one]
    ring
  calc
    _ ≤ (PolynomialFullHead.periodConstant ^ η * (Y * (N : ℝ)) ^ η) *
        ∑ h ∈ H, a h :=
      LongPeriodLoss.norm_sum_le_of_period_loss H (fun h hh => (hHeads h hh).1)
        hY0.le hN0.le hη.le _ a ha hf
    _ = (PolynomialFullHead.periodConstant ^ η * (Y * (N : ℝ)) ^ η) *
        ((C₀ * W) * ∑ h ∈ H, ((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
          rawLongPeriodicError (formalCoefficientPeriodNat h) Y ((N : ℝ) / (h : ℝ)) J) := by
      rw [hsumA]
    _ ≤ (PolynomialFullHead.periodConstant ^ η * (Y * (N : ℝ)) ^ η) *
        ((C₀ * W) * (C₁ * S ^ δ * LongHead.terms Y N J S)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsum Y N J S hY0.le hN0.le hJ0.le hS H hHeads)
          (mul_nonneg hC₀.le hW))
        (mul_nonneg (Real.rpow_nonneg PolynomialFullHead.periodConstant_pos.le _)
          (Real.rpow_nonneg (mul_nonneg hY0.le hN0.le) _))
    _ = _ := by dsimp only [W]; ring

theorem formalPolynomialSmallHeadNontrivialTailAverage_long_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J S : ℝ,
        1 ≤ Y → 1 ≤ J → J ≤ Y → 0 < S →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc 1 N).filter
          (fun h => squarefreePart h = 1 ∧ (h : ℝ) ≤ S),
        formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ))
          (Real.sqrt Y) N α h (polynomialNontrivialTails N h)‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (Y * (N : ℝ)) ^ η * S ^ δ * LongHead.terms Y N J S := by
  obtain ⟨U, C, hC, hbound⟩ :=
    formalHeadPolynomialAverage_long_small_heads_bound poisson hMS hLS hOLS hH hη hδ
  refine ⟨U, C, hC, ?_⟩
  intro w Y J S hY hJ hJY hS N hN α hα
  apply hbound w Y J S hY hJ hJY hS N hN α hα
  intro h hh
  obtain ⟨hI, hh⟩ := Finset.mem_filter.mp hh
  exact ⟨by have := (Finset.mem_Icc.mp hI).1; omega, hh.1, hh.2⟩

#print axioms formalHeadPolynomialAverage_long_small_heads_bound
#print axioms formalPolynomialSmallHeadNontrivialTailAverage_long_bound

end EllipticFirstMoment
