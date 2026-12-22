import EllipticFirstMoment.PowerfulHeadRowSum
import EllipticFirstMoment.PowerfulHeadRemainderSum

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The large-head bound for the original twisted coefficient average

The exact row/remainder decomposition and the proved two estimates are
combined for every finite set of original heads. The error includes
d² U^(1+eta)/(AB), introduced by two-dimensional Poisson after removing
the b-row mean. No large-head estimate is supplied as a premise.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem primeTwistedHeadAverage_large_bound
    (poisson : StandardPoissonTwo) (hHasse : PrimeCubicHasseInput) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ V : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B S U : ℝ,
      0 ≤ K → 1 ≤ A → 1 ≤ B → 0 < S → 0 < U →
      (∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) →
      ∀ d : ℕ, d.Prime → 3 < d → ∀ β : ℕ → ℂ, (∀ h, ‖β h‖ ≤ 1) →
      ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ U) →
      ‖primeTwistedHeadAverage w A B d β H‖ ≤
        C * ((2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w +
          (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          (S ^ (-δ) + (1 / A) * U ^ η +
            ((d : ℝ) * U ^ (1 / 2 + η) / B +
              (d : ℝ) ^ 2 * U ^ (1 + η) / (A * B))) := by
  obtain ⟨C₁, hC₁, hrow⟩ := primeTwistedFirstHeadRowAverage_tail_bound
    hHasse hδ hδmax hη
  obtain ⟨V, C₂, hC₂, hrem⟩ := primeTwistedHeadRemainder_sum_bound poisson hHasse hη
  refine ⟨V, C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro w K A B S U hK hA hB hS hU hsupport d hd hd3 β hβ H hH
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let Q₁ : ℝ := (2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w
  let Q₂ : ℝ := (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let E₁ : ℝ := S ^ (-δ) + (1 / A) * U ^ η
  let E₂ : ℝ := (d : ℝ) * U ^ (1 / 2 + η) / B +
    (d : ℝ) ^ 2 * U ^ (1 + η) / (A * B)
  have hq₀ := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) w
  have hQ₁ : 0 ≤ Q₁ := by dsimp only [Q₁]; positivity
  have hQ₂ : 0 ≤ Q₂ := apply_nonneg _ _
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hbrow := hrow w K A B S U hK hA hB hS hU hsupport d hd hd3 β hβ H hH
  have hbrem := hrem w d hd hd3 A B U hA0 hB0 hU β H (fun h _ => hβ h)
    (fun h hh => ⟨(hH h hh).1, (hH h hh).2.1, (hH h hh).2.2.2⟩)
  have hrow' :
      ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d‖ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₁ := by
    calc
      _ ≤ C₁ * (2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w * E₁ := hbrow
      _ = (C₁ * Q₁) * E₁ := by dsimp only [Q₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right hC₂.le)
          (le_add_of_nonneg_right hQ₂) hQ₁ (add_pos hC₁ hC₂).le) hE₁
  have hrem' :
      ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRemainderAverage w A B h d‖ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₂ := by
    calc
      _ ≤ C₂ * Q₂ * E₂ := hbrem
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_left hC₁.le)
          (le_add_of_nonneg_left hQ₁) hQ₂ (add_pos hC₁ hC₂).le) hE₂
  rw [primeTwistedHeadAverage_eq_row_and_remainder hHasse w hA0 hB0 hd β H]
  calc
    _ ≤ ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d‖ +
        ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
          firstHeadRemainderAverage w A B h d‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * (Q₁ + Q₂) * E₁ + (C₁ + C₂) * (Q₁ + Q₂) * E₂ :=
      add_le_add hrow' hrem'
    _ = _ := by dsimp only [Q₁, Q₂, E₁, E₂]; ring

#print axioms primeTwistedHeadAverage_large_bound

end EllipticFirstMoment
