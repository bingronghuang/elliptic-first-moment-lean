import EllipticFirstMoment.LogLowerHeightChange
import EllipticFirstMoment.LogTargets

set_option autoImplicit false
set_option maxHeartbeats 600000

/-! The numerical last step after the actual prime count and primitive
transfer.  The displayed bridge inequality is an internal proof obligation,
not an upstream input or a certificate of the whole lower bound. -/

namespace EllipticFirstMoment
namespace LogLowerParameters

theorem height_lower_assembly (M : ℝ → ℝ) {c C L δ ε Y₁ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hδε : 9 * δ / 2 ≤ ε) (hY₁ : 3 ≤ Y₁)
    (hbridge : ∀ Y X : ℝ, Y₁ ≤ Y → Y ≤ X →
      L * Y * (Real.log Y) ^ (6 * (1 + δ)) ≤ X →
      c * Y ^ (5 / 6 : ℝ) * (Real.log Y) ^ (1 + δ) ≤
        C * (Real.log Y) ^ (11 / 18 + δ / 2) * Real.log X * M X) :
    ∃ c₀ X₀ : ℝ, 0 < c₀ ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c₀ * X ^ (5 / 6 : ℝ) / (Real.log X) ^ (101 / 18 + ε) ≤ M X := by
  let b : ℝ := 7 / 18 + δ / 2
  let a : ℝ := 6 * (1 + δ)
  let p : ℝ := 101 / 18 + 9 * δ / 2
  let c₀ : ℝ := c / (C * L ^ (5 / 6 : ℝ) * (2 : ℝ) ^ b)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  obtain ⟨X₁, hX₁, hheight⟩ := height_change L a Y₁ hL ha (by linarith only [hY₁])
  refine ⟨c₀, max X₁ (Real.exp 1), hc₀, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hX₁X : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁X
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 3).trans_le hX3
  have hlogX1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr ((le_max_right _ _).trans hX)
  have hlogX : 0 < Real.log X := zero_lt_one.trans_le hlogX1
  let Y : ℝ := X / (L * (Real.log X) ^ a)
  obtain ⟨hYlarge, hYX, hlogXY, hheightY⟩ := hheight X hX₁X
  change Y₁ ≤ Y at hYlarge
  change Y ≤ X at hYX
  change Real.log X ≤ 2 * Real.log Y at hlogXY
  change L * Y * (Real.log Y) ^ a ≤ X at hheightY
  have hY3 : 3 ≤ Y := hY₁.trans hYlarge
  have hY0 : 0 < Y := (by norm_num : (0 : ℝ) < 3).trans_le hY3
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith only [hY3])
  have hcoef : 0 < C * (Real.log Y) ^ (11 / 18 + δ / 2) * Real.log X := by positivity
  have hmain := hbridge Y X hYlarge hYX hheightY
  have hratio : (c / C) * Y ^ (5 / 6 : ℝ) * (Real.log Y) ^ b / Real.log X ≤ M X := by
    have heq : (C * (Real.log Y) ^ (11 / 18 + δ / 2) * Real.log X) *
        ((c / C) * Y ^ (5 / 6 : ℝ) * (Real.log Y) ^ b / Real.log X) =
        c * Y ^ (5 / 6 : ℝ) * (Real.log Y) ^ (1 + δ) := by
      have hpow : (Real.log Y) ^ (11 / 18 + δ / 2) * (Real.log Y) ^ b =
          (Real.log Y) ^ (1 + δ) := by
        rw [← Real.rpow_add hlogY]
        congr 1
        dsimp only [b]
        ring
      field_simp [hC.ne', hlogX.ne']
      ring_nf at hpow ⊢
      nlinarith only [hpow]
    rw [← heq] at hmain
    exact (mul_le_mul_iff_right₀ hcoef).mp (by simpa only [mul_comm] using hmain)
  have hlogb : (Real.log X) ^ b / (2 : ℝ) ^ b ≤ (Real.log Y) ^ b := by
    rw [← Real.div_rpow hlogX.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity)
      (by linarith only [hlogXY]) hb
  have hYpow : Y ^ (5 / 6 : ℝ) =
      X ^ (5 / 6 : ℝ) / (L ^ (5 / 6 : ℝ) * (Real.log X) ^ (5 * (1 + δ))) := by
    dsimp only [Y]
    rw [Real.div_rpow hX0.le (by positivity), Real.mul_rpow hL0.le (by positivity),
      ← Real.rpow_mul hlogX.le]
    congr 2
    dsimp only [a]
    ring
  have hshape : (c / C) * Y ^ (5 / 6 : ℝ) *
      ((Real.log X) ^ b / (2 : ℝ) ^ b) / Real.log X =
        c₀ * X ^ (5 / 6 : ℝ) / (Real.log X) ^ p := by
    rw [hYpow]
    have hp : (Real.log X) ^ p * (Real.log X) ^ b =
        (Real.log X) ^ (5 * (1 + δ)) * Real.log X := by
      calc
        _ = (Real.log X) ^ (p + b) := (Real.rpow_add hlogX _ _).symm
        _ = (Real.log X) ^ (5 * (1 + δ) + 1) := by
          congr 1
          dsimp only [p, b]
          ring
        _ = _ := by rw [Real.rpow_add hlogX, Real.rpow_one]
    dsimp only [c₀]
    field_simp [hC.ne', hlogX.ne', (Real.rpow_pos_of_pos hlogX p).ne',
      (Real.rpow_pos_of_pos hlogX (5 * (1 + δ))).ne',
      (Real.rpow_pos_of_pos hL0 (5 / 6 : ℝ)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b).ne']
    nlinarith only [hp]
  have hfinal : c₀ * X ^ (5 / 6 : ℝ) / (Real.log X) ^ p ≤ M X := by
    rw [← hshape]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogb (by positivity)) hlogX.le).trans hratio
  exact (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos hlogX p)
    (Real.rpow_le_rpow_of_exponent_le hlogX1 (by dsimp only [p]; linarith only [hδε]))).trans hfinal

#print axioms height_lower_assembly

end LogLowerParameters
end EllipticFirstMoment
