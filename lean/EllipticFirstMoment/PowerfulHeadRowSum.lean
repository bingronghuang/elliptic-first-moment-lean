import EllipticFirstMoment.PowerfulHeadRowAverage
import EllipticFirstMoment.HeadRowTail

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The row contribution summed over the original powerful heads

The Jacobi phase and coefficient beta remain in the original finite
head sum. The pointwise CRT row estimate, the actual compact lattice
average and the proved complete-head tail give the two error terms.
The constant is uniform in the twist prime, smoothing weight, scales
and finite set of heads.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem primeTwistedFirstHeadRowAverage_tail_bound
    (hHasse : PrimeCubicHasseInput) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B S U : ℝ,
      0 ≤ K → 1 ≤ A → 1 ≤ B → 0 < S → 0 < U →
      (∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) →
      ∀ d : ℕ, d.Prime → 3 < d → ∀ β : ℕ → ℂ, (∀ h, ‖β h‖ ≤ 1) →
      ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ U) →
      ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d‖ ≤
          C * (2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w *
            (S ^ (-δ) + (1 / A) * U ^ η) := by
  obtain ⟨C, hC, hsum⟩ := head_row_divisor_tail_bound 1 hδ hδmax hη
  refine ⟨C, hC, ?_⟩
  intro w K A B S U hK hA hB hS hU hsupport d hd hd3 β hβ H hH
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let Q : ℝ := (SchwartzMap.seminorm ℂ 0 0) w
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ‖(β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d‖ ≤
      ((2 * K + 1) ^ 2 * Q) *
        ((h.divisors.card : ℝ) ^ 1 *
          ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) / Real.sqrt h *
          (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)) := by
    have hrow := primeTwistedFirstHeadRowAverage_bound hHasse w hK hA hB hsupport
      hd hd3 (hH h hh).1.ne' (hH h hh).2.1
    have hcoeff : ‖β h / (Real.sqrt h : ℂ)‖ ≤ 1 / Real.sqrt h := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hβ h) (Real.sqrt_nonneg _)
    calc
      _ = ‖β h / (Real.sqrt h : ℂ)‖ *
          ‖(jacobiSym (h : ℤ) d : ℂ) * firstHeadRowAverage w A B h d‖ := by
        rw [← norm_mul]
        congr 1
        ring
      _ ≤ (1 / Real.sqrt h) *
          ((2 * K + 1) ^ 2 * (h.divisors.card : ℝ) * Q *
            ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) *
            (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)) :=
        mul_le_mul hcoeff hrow (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_one]; ring
  calc
    _ ≤ ∑ h ∈ H, ‖(β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, ((2 * K + 1) ^ 2 * Q) *
        ((h.divisors.card : ℝ) ^ 1 *
          ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) / Real.sqrt h *
          (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)) :=
      Finset.sum_le_sum hpoint
    _ = ((2 * K + 1) ^ 2 * Q) *
        (∑ h ∈ H, (h.divisors.card : ℝ) ^ 1 *
          ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) / Real.sqrt h *
          (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * K + 1) ^ 2 * Q) * (C * (S ^ (-δ) + (1 / A) * U ^ η)) :=
      mul_le_mul_of_nonneg_left (hsum S U A hS hU hA0 H hH) (by positivity)
    _ = _ := by dsimp only [Q]; ring

#print axioms primeTwistedFirstHeadRowAverage_tail_bound

end EllipticFirstMoment
