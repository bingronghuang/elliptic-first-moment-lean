import EllipticFirstMoment.UntwistedHeadAverage
import EllipticFirstMoment.OneCoordinateRowCompletion
import EllipticFirstMoment.HeadRowTail

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The original untwisted three-term powerful tail

The original formalCoefficient0 average is used without any artificial
good-reduction mask. Single-coordinate completion and the original
complete-head row mass prove S^(-delta)+N^eta/A+N^(1/2+eta)/B.
This is the untwisted display lf:powerful-tail, with explicit uniform
Schwartz-seminorm dependence. Source awaiting review and compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem firstHeadRemainderAverage_one_sum_sharp_bound
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B N : ℝ, 0 ≤ K → 1 ≤ A → 0 < B → 0 < N →
      (∀ z, w z ≠ 0 → |z.1| ≤ K) →
      ∀ β : ℕ → ℂ, ∀ H : Finset ℕ, (∀ h ∈ H, ‖β h‖ ≤ 1) →
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N) →
      ‖∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1‖ ≤
        C * (2 * K + 1) * (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (N ^ (1 / 2 + η) / B) := by
  obtain ⟨V, C₀, hC₀, hcomplete⟩ := compact_one_coordinate_row_zero_bound
  obtain ⟨C₁, hC₁, hmass⟩ := first_head_completion_mass (u := 1) (by norm_num) hη
  have hsmall : (0 : ℝ) < covarianceSmallModulus := by norm_num [covarianceSmallModulus]
  refine ⟨V, 2 * C₀ * covarianceSmallModulus * C₁, by positivity, ?_⟩
  intro w K A B N hK hA hB hN hsupport β H hβ hheads
  let Q := (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M : ℝ := C₀ * (2 * K + 1) * Q
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ‖(β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1‖ ≤
      M * (2 * covarianceSmallModulus / B) *
        ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) := by
    let c := covarianceHeadPeriod 1 (powerfulPart h)
    letI : NeZero c := ⟨(covarianceHeadPeriod_pos (by decide : 0 < (1 : ℕ)) _).ne'⟩
    let G := covarianceHeadResidue 1 (powerfulPart h) h 1 1 1
    let T : ℝ := (h.divisors.card : ℝ)
    let R : ℝ := ((∏ p ∈ (powerfulPart h).primeFactors, p : ℕ) : ℝ)
    have hG (a b : ZMod c) : ‖G a b‖ ≤ T := by
      simpa only [G, T, covarianceHeadResidue, Complex.norm_real, Real.norm_eq_abs,
        Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH a.val b.val h 1 1 1
    have herror : ‖firstHeadRemainderAverage w A B h 1‖ ≤ M * (2 * T) * (c : ℝ) / B := by
      rw [firstHeadRemainderAverage_one_eq_periodic hH w hA0 hB
        (hheads h hh).1.ne' (hheads h hh).2.1]
      exact hcomplete w K A B hK hA hB hsupport c (periodicRowRemainder G)
        (2 * T) (by dsimp only [T]; positivity)
        (periodicRowRemainder_norm_le G hG) (periodicRowRemainder_sum G)
    have hc : (c : ℝ) ≤ (covarianceSmallModulus : ℝ) * R := by
      have hcN : c ≤ covarianceSmallModulus * ∏ p ∈ (powerfulPart h).primeFactors, p := by
        simpa only [one_mul] using covarianceHeadPeriod_le_radical
          (by decide : 0 < (1 : ℕ)) (powerfulPart h)
      dsimp only [R]
      exact_mod_cast hcN
    have hα : ‖β h / (Real.sqrt h : ℂ)‖ ≤ 1 / Real.sqrt h := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hβ h hh) (Real.sqrt_nonneg _)
    rw [norm_mul]
    calc
      _ ≤ (1 / Real.sqrt h) * (M * (2 * T) * (c : ℝ) / B) :=
        mul_le_mul hα herror (norm_nonneg _) (by positivity)
      _ ≤ (1 / Real.sqrt h) * (M * (2 * T) * ((covarianceSmallModulus : ℝ) * R) / B) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc
            (mul_nonneg hM (by dsimp only [T]; positivity))) hB.le) (by positivity)
      _ = _ := by
        simp only [covariancePowerfulIndexWeight, Real.rpow_one]
        dsimp only [T, R]
        ring
  have hmass' : (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) ≤
      C₁ * N ^ (1 / 2 + η) := hmass N hN H hheads
  calc
    _ ≤ ∑ h ∈ H, ‖(β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, M * (2 * covarianceSmallModulus / B) *
        ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) := Finset.sum_le_sum hpoint
    _ = M * (2 * covarianceSmallModulus / B) *
        ∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ M * (2 * covarianceSmallModulus / B) * (C₁ * N ^ (1 / 2 + η)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = _ := by dsimp only [M, Q]; ring

theorem untwistedHeadAverage_large_bound
    (hH : PrimeCubicHasseInput) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ V : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B S N : ℝ,
      0 ≤ K → 1 ≤ A → 1 ≤ B → 0 < S → 0 < N →
      (∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) →
      ∀ β : ℕ → ℂ, ∀ H : Finset ℕ, (∀ h ∈ H, ‖β h‖ ≤ 1) →
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N) →
      ‖untwistedHeadAverage w A B β H‖ ≤
        C * ((2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w +
          (2 * K + 1) * (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          (S ^ (-δ) + (1 / A) * N ^ η + N ^ (1 / 2 + η) / B) := by
  obtain ⟨C₁, hC₁, hrowmass⟩ := head_row_divisor_tail_bound 1 hδ hδmax hη
  obtain ⟨V, C₂, hC₂, hrem⟩ := firstHeadRemainderAverage_one_sum_sharp_bound hH hη
  refine ⟨V, C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro w K A B S N hK hA hB hS hN hsupport β H hβ hheads
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let Q₁ : ℝ := (2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w
  let Q₂ : ℝ := (2 * K + 1) * (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let E₁ : ℝ := S ^ (-δ) + (1 / A) * N ^ η
  let E₂ : ℝ := N ^ (1 / 2 + η) / B
  let L (h : ℕ) : ℝ := (h.divisors.card : ℝ) ^ 1 *
    ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) / Real.sqrt h *
      (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)
  have hQ₁ : 0 ≤ Q₁ := mul_nonneg (sq_nonneg _) (apply_nonneg _ _)
  have hQ₂ : 0 ≤ Q₂ := mul_nonneg (by linarith) (apply_nonneg _ _)
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hrowpoint (h : ℕ) (hh : h ∈ H) :
      ‖(β h / (Real.sqrt h : ℂ)) * firstHeadRowAverage w A B h 1‖ ≤ Q₁ * L h := by
    have hrow := firstHeadRowAverage_one_bound hH w hK hA hB hsupport (hheads h hh).1.ne'
    have hcoeff : ‖β h / (Real.sqrt h : ℂ)‖ ≤ 1 / Real.sqrt h := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hβ h hh) (Real.sqrt_nonneg _)
    rw [norm_mul]
    calc
      _ ≤ (1 / Real.sqrt h) *
          ((2 * K + 1) ^ 2 * (h.divisors.card : ℝ) * (SchwartzMap.seminorm ℂ 0 0) w *
            ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) *
            (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A)) :=
        mul_le_mul hcoeff hrow (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [Q₁, L]; rw [pow_one]; ring
  have hrow : ‖∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRowAverage w A B h 1‖ ≤
      C₁ * Q₁ * E₁ := by
    calc
      _ ≤ ∑ h ∈ H, ‖(β h / (Real.sqrt h : ℂ)) * firstHeadRowAverage w A B h 1‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ H, Q₁ * L h := Finset.sum_le_sum hrowpoint
      _ = Q₁ * ∑ h ∈ H, L h := (Finset.mul_sum _ _ _).symm
      _ ≤ Q₁ * (C₁ * E₁) := mul_le_mul_of_nonneg_left
        (hrowmass S N A hS hN hA0 H hheads) hQ₁
      _ = _ := by ring
  have hrem' := hrem w K A B N hK hA hB0 hN (fun z hz => (hsupport z hz).1)
    β H hβ (fun h hh => ⟨(hheads h hh).1, (hheads h hh).2.1, (hheads h hh).2.2.2⟩)
  have hbrem : ‖∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1‖ ≤
      C₂ * Q₂ * E₂ := by simpa only [Q₂, E₂, mul_assoc] using hrem'
  have hrowup : C₁ * Q₁ * E₁ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₁ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₂.le)
        (le_add_of_nonneg_right hQ₂) hQ₁ (add_pos hC₁ hC₂).le) hE₁
  have hremup : C₂ * Q₂ * E₂ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₂ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hC₁.le)
        (le_add_of_nonneg_left hQ₁) hQ₂ (add_pos hC₁ hC₂).le) hE₂
  rw [untwistedHeadAverage_eq_row_and_remainder hH w hA0 hB0 β H]
  calc
    _ ≤ ‖∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRowAverage w A B h 1‖ +
        ‖∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₁ + (C₁ + C₂) * (Q₁ + Q₂) * E₂ :=
      add_le_add (hrow.trans hrowup) (hbrem.trans hremup)
    _ = _ := by dsimp only [Q₁, Q₂, E₁, E₂]; ring

#print axioms firstHeadRemainderAverage_one_sum_sharp_bound
#print axioms untwistedHeadAverage_large_bound

end EllipticFirstMoment
