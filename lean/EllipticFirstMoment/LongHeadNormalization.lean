import EllipticFirstMoment.LongHeadSeries
import EllipticFirstMoment.LongDyadicSummation
import EllipticFirstMoment.PolynomialFullHeadSummation

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The seven long-mean errors summed over the actual small heads

The index h includes its factors at 2 and 3. Its actual period is bounded
by c0 times its radical, and the exact substitution L=N/h is made before
applying the proved head series. All constants precede the finite set,
the height, the cutoff and both splitting parameters.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace LongHead

noncomputable def periodExponent : Fin 7 → ℝ := ![7, 3, 3 / 2, 3, 23 / 8, 39 / 8, 1]

noncomputable def lengthExponent : Fin 7 → ℝ := ![2, 1 / 2, 1, 3 / 2, 3 / 8, 7 / 8, 1 / 2]

noncomputable def headExponent : Fin 7 → ℝ := ![3 / 2, 1, 0, 0, 17 / 16, 25 / 16, 0]

noncomputable def baseCoefficient (Y J : ℝ) : Fin 7 → ℝ := ![
  Real.sqrt J / Y ^ (17 / 12 : ℝ),
  Real.sqrt J / Y ^ (5 / 12 : ℝ),
  1 / (Y ^ (2 / 3 : ℝ) * Real.sqrt J),
  1 / (Y ^ (7 / 6 : ℝ) * Real.sqrt J),
  1 / Y ^ (13 / 48 : ℝ),
  1 / Y ^ (37 / 48 : ℝ),
  1 / Real.sqrt Y]

noncomputable def terms (Y N J S : ℝ) : ℝ :=
  ∑ i : Fin 7, baseCoefficient Y J i * N ^ lengthExponent i * S ^ headExponent i

theorem periodExponent_nonneg (i : Fin 7) : 0 ≤ periodExponent i := by
  fin_cases i <;> norm_num [periodExponent]

theorem lengthExponent_pos (i : Fin 7) : 0 < lengthExponent i := by
  fin_cases i <;> norm_num [lengthExponent]

theorem headExponent_nonneg (i : Fin 7) : 0 ≤ headExponent i := by
  fin_cases i <;> norm_num [headExponent]

theorem baseCoefficient_nonneg {Y J : ℝ} (hY : 0 ≤ Y) (hJ : 0 ≤ J)
    (i : Fin 7) : 0 ≤ baseCoefficient Y J i := by
  fin_cases i <;> dsimp [baseCoefficient] <;> positivity

theorem terms_nonneg {Y N J S : ℝ}
    (hY : 0 ≤ Y) (hN : 0 ≤ N) (hJ : 0 ≤ J) (hS : 0 ≤ S) :
    0 ≤ terms Y N J S :=
  Finset.sum_nonneg (fun i _ => mul_nonneg
    (mul_nonneg (baseCoefficient_nonneg hY hJ i) (Real.rpow_nonneg hN _))
    (Real.rpow_nonneg hS _))

theorem rawLongPeriodicError_eq_sum (c Y P J : ℝ) :
    rawLongPeriodicError c Y P J =
      ∑ i : Fin 7, baseCoefficient Y J i * c ^ periodExponent i * P ^ lengthExponent i := by
  simp [rawLongPeriodicError, baseCoefficient, periodExponent, lengthExponent,
    Fin.sum_univ_succ, Real.rpow_ofNat, Real.sqrt_eq_rpow]
  <;> ring

theorem terms_eq (Y N J S : ℝ) :
    terms Y N J S =
      Real.sqrt J * (N ^ 2 * S ^ (3 / 2 : ℝ) / Y ^ (17 / 12 : ℝ) +
        Real.sqrt N * S / Y ^ (5 / 12 : ℝ)) +
      (N / Y ^ (2 / 3 : ℝ) + N ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J +
      N ^ (3 / 8 : ℝ) * S ^ (17 / 16 : ℝ) / Y ^ (13 / 48 : ℝ) +
      N ^ (7 / 8 : ℝ) * S ^ (25 / 16 : ℝ) / Y ^ (37 / 48 : ℝ) +
      Real.sqrt N / Real.sqrt Y := by
  simp [terms, baseCoefficient, lengthExponent, headExponent,
    Fin.sum_univ_succ, Real.rpow_ofNat, Real.sqrt_eq_rpow]
  <;> ring

theorem rawLongPeriodicError_mono_period {c d Y P J : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    rawLongPeriodicError c Y P J ≤ rawLongPeriodicError d Y P J := by
  rw [rawLongPeriodicError_eq_sum, rawLongPeriodicError_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hc hcd (periodExponent_nonneg i))
      (baseCoefficient_nonneg hY hJ i)) (Real.rpow_nonneg hP _)

/-- The exact normalization, including the external factor h^(-1/2). -/
theorem monomial_normalize {N : ℝ} (hN : 0 ≤ N) {h : ℕ} (hh : 0 < h)
    (u a : ℝ) :
    (PolynomialFullHead.periodConstant * PolynomialFullHead.radical h) ^ u *
        (N / (h : ℝ)) ^ a / Real.sqrt h =
      PolynomialFullHead.periodConstant ^ u * N ^ a * powerfulWeight u (a + 1 / 2) h := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  rw [Real.mul_rpow PolynomialFullHead.periodConstant_pos.le
      (PolynomialFullHead.radical_pos h).le,
    Real.div_rpow hN hhR.le, Real.sqrt_eq_rpow]
  unfold powerfulWeight PolynomialFullHead.radical
  rw [Real.rpow_neg hhR.le, Real.rpow_add hhR]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem period_majorant_normalize (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    {h : ℕ} (hh : 0 < h) (Y J : ℝ) :
    ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        rawLongPeriodicError
          (PolynomialFullHead.periodConstant * PolynomialFullHead.radical h)
          Y (N / (h : ℝ)) J =
      ∑ i : Fin 7, baseCoefficient Y J i *
        PolynomialFullHead.periodConstant ^ periodExponent i * N ^ lengthExponent i *
        ((h.divisors.card : ℝ) ^ k *
          powerfulWeight (periodExponent i) (lengthExponent i + 1 / 2) h) := by
  rw [rawLongPeriodicError_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = baseCoefficient Y J i * (h.divisors.card : ℝ) ^ k *
        ((PolynomialFullHead.periodConstant * PolynomialFullHead.radical h) ^ periodExponent i *
          (N / (h : ℝ)) ^ lengthExponent i / Real.sqrt h) := by ring
    _ = _ := by rw [monomial_normalize hN hh]; ring

theorem seven_head_series (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Fin 7 → ℝ, (∀ i, 0 < C i) ∧
      ∀ i : Fin 7, ∀ S : ℝ, 0 < S → ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
        (∑ h ∈ H, (h.divisors.card : ℝ) ^ k *
          powerfulWeight (periodExponent i) (lengthExponent i + 1 / 2) h) ≤
            C i * S ^ (headExponent i + δ) := by
  have hs (i : Fin 7) := headWeight_divisor_head_bound k
    (u := periodExponent i) (v := lengthExponent i + 1 / 2)
    (δ := headExponent i + δ) (periodExponent_nonneg i)
    (by have := headExponent_nonneg i; linarith)
    (by fin_cases i <;> norm_num [periodExponent, lengthExponent, headExponent] <;> linarith)
  choose C hC hsum using hs
  exact ⟨C, hC, hsum⟩

/-- Every small head of the actual polynomial, with any fixed divisor power. -/
theorem error_head_sum_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y N J S : ℝ,
      0 ≤ Y → 0 ≤ N → 0 ≤ J → 0 < S → ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        rawLongPeriodicError (formalCoefficientPeriodNat h) Y (N / (h : ℝ)) J) ≤
          C * S ^ δ * terms Y N J S := by
  obtain ⟨C, hC, hsum⟩ := seven_head_series k hδ
  let B := ∑ i : Fin 7, PolynomialFullHead.periodConstant ^ periodExponent i * C i
  have hCi (i : Fin 7) :
      PolynomialFullHead.periodConstant ^ periodExponent i * C i ≤ B :=
    Finset.single_le_sum (fun j _ => mul_nonneg
      (Real.rpow_nonneg PolynomialFullHead.periodConstant_pos.le _) (hC j).le)
      (Finset.mem_univ i)
  have hB : 0 < B := (mul_pos
    (Real.rpow_pos_of_pos PolynomialFullHead.periodConstant_pos _) (hC 0)).trans_le (hCi 0)
  refine ⟨B, hB, ?_⟩
  intro Y N J S hY hN hJ hS H hH
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          rawLongPeriodicError (formalCoefficientPeriodNat h) Y (N / (h : ℝ)) J ≤
        ∑ i : Fin 7, baseCoefficient Y J i *
          PolynomialFullHead.periodConstant ^ periodExponent i * N ^ lengthExponent i *
          ((h.divisors.card : ℝ) ^ k *
            powerfulWeight (periodExponent i) (lengthExponent i + 1 / 2) h) := by
    rw [← period_majorant_normalize k hN (hH h hh).1 Y J]
    exact mul_le_mul_of_nonneg_left
      (rawLongPeriodicError_mono_period (Nat.cast_nonneg _)
        (PolynomialFullHead.period_le_radical h) hY
        (div_nonneg hN (Nat.cast_nonneg h)) hJ) (by positivity)
  calc
    _ ≤ ∑ h ∈ H, ∑ i : Fin 7, baseCoefficient Y J i *
        PolynomialFullHead.periodConstant ^ periodExponent i * N ^ lengthExponent i *
        ((h.divisors.card : ℝ) ^ k *
          powerfulWeight (periodExponent i) (lengthExponent i + 1 / 2) h) :=
      Finset.sum_le_sum hpoint
    _ = ∑ i : Fin 7, baseCoefficient Y J i *
        PolynomialFullHead.periodConstant ^ periodExponent i * N ^ lengthExponent i *
        (∑ h ∈ H, (h.divisors.card : ℝ) ^ k *
          powerfulWeight (periodExponent i) (lengthExponent i + 1 / 2) h) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
    _ ≤ ∑ i : Fin 7, baseCoefficient Y J i *
        PolynomialFullHead.periodConstant ^ periodExponent i * N ^ lengthExponent i *
        (C i * S ^ (headExponent i + δ)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hsum i S hS H hH)
        (mul_nonneg (mul_nonneg (baseCoefficient_nonneg hY hJ i)
          (Real.rpow_nonneg PolynomialFullHead.periodConstant_pos.le _))
          (Real.rpow_nonneg hN _))
    _ ≤ ∑ i : Fin 7, B * S ^ δ *
        (baseCoefficient Y J i * N ^ lengthExponent i * S ^ headExponent i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.rpow_add hS]
      calc
        _ = (PolynomialFullHead.periodConstant ^ periodExponent i * C i) *
            (S ^ δ * (baseCoefficient Y J i * N ^ lengthExponent i * S ^ headExponent i)) := by ring
        _ ≤ B * (S ^ δ *
            (baseCoefficient Y J i * N ^ lengthExponent i * S ^ headExponent i)) :=
          mul_le_mul_of_nonneg_right (hCi i) (mul_nonneg (Real.rpow_nonneg hS.le _)
            (mul_nonneg (mul_nonneg (baseCoefficient_nonneg hY hJ i)
              (Real.rpow_nonneg hN _)) (Real.rpow_nonneg hS.le _)))
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum]; rfl

#print axioms periodExponent
#print axioms lengthExponent
#print axioms headExponent
#print axioms baseCoefficient
#print axioms terms
#print axioms periodExponent_nonneg
#print axioms lengthExponent_pos
#print axioms headExponent_nonneg
#print axioms baseCoefficient_nonneg
#print axioms terms_nonneg
#print axioms rawLongPeriodicError_eq_sum
#print axioms terms_eq
#print axioms rawLongPeriodicError_mono_period
#print axioms monomial_normalize
#print axioms period_majorant_normalize
#print axioms seven_head_series
#print axioms error_head_sum_bound

end LongHead

end EllipticFirstMoment
