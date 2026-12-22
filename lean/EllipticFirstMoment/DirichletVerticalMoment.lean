import EllipticFirstMoment.DirichletCubicMoment
import EllipticFirstMoment.VerticalIntegralCauchy

/-! Cauchy's inequality applied to the actual lifted cubic family of
Dirichlet L-functions. The constant precedes all arithmetic parameters.
Draft pending compilation; not included in the certified root. -/

namespace EllipticFirstMoment

open Finset MeasureTheory
open scoped Classical

theorem lifted_cube_L_integral_sqrt_moment (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ],
      ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      ∀ T : ℝ, 1 ≤ T →
      (∫ t : ℝ in Set.Icc (-T) T, Real.sqrt (∑ χ ∈ s,
        ‖dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) t‖ ^ 2)) ≤
        C * (q : ℝ) ^ (1 / 2 + δ) * T ^ (1 + δ) := by
  obtain ⟨C₀, hC₀, hmean⟩ := lifted_cube_L_mean_square hMS c₀ hc₀
    (show 0 < 2 * δ by linarith)
  refine ⟨Real.sqrt (2 * C₀), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro q ℓ _ _ hq hℓ s ξ T hT
  let ρ (χ : DirichletCharacter ℂ q) :=
    (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hcauchy := integral_sqrt_sum_sq_le s (fun χ => dirichletCriticalL (ρ χ))
    (fun χ _ => dirichletCriticalL_continuous (ρ χ)) hTpos
  have hsq :
      (∫ t : ℝ in Set.Icc (-T) T, Real.sqrt (∑ χ ∈ s,
        ‖dirichletCriticalL (ρ χ) t‖ ^ 2)) ^ 2 ≤
      (2 * T) * (C₀ * ((q : ℝ) * T) ^ (1 + 2 * δ)) :=
    hcauchy.trans (mul_le_mul_of_nonneg_left (hmean q ℓ hq hℓ s ξ T hT) (by positivity))
  have hrhs :
      (Real.sqrt (2 * C₀) * (q : ℝ) ^ (1 / 2 + δ) * T ^ (1 + δ)) ^ 2 =
      (2 * T) * (C₀ * ((q : ℝ) * T) ^ (1 + 2 * δ)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast hqpos.le, ← Real.rpow_mul_natCast hTpos.le,
      Real.mul_rpow hqpos.le hTpos.le]
    have he₁ : (1 / 2 + δ) * (2 : ℝ) = 1 + 2 * δ := by ring
    have he₂ : (1 + δ) * (2 : ℝ) = 1 + (1 + 2 * δ) := by ring
    simp only [Nat.cast_ofNat]
    rw [he₁, he₂, Real.rpow_add hTpos, Real.rpow_one]
    ring
  have hleft : 0 ≤ ∫ t : ℝ in Set.Icc (-T) T, Real.sqrt (∑ χ ∈ s,
      ‖dirichletCriticalL (ρ χ) t‖ ^ 2) :=
    integral_nonneg (fun _ => Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hleft (by positivity)).mp
  rwa [hrhs]

end EllipticFirstMoment
