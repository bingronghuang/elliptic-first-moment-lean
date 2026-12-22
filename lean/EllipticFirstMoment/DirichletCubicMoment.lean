import EllipticFirstMoment.DirichletMeanSquareInput
import EllipticFirstMoment.CubeCharacterFibers

/-! The ordinary L-function moment for the actual lifted cubic character
map in `raw:dirichlet-L-moment`. The only analytic input is the classical
mean-square estimate declared in `DirichletMeanSquareInput`; the fiber
multiplicity and its uniform small-power bound are proved in the project.

Draft pending compilation. It is not imported by the certified root.
-/

namespace EllipticFirstMoment

open Finset MeasureTheory
open scoped Classical

theorem three_pow_primeFactors_card_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      ((3 ^ q.primeFactors.card : ℕ) : ℝ) ≤ C * (q : ℝ) ^ η := by
  obtain ⟨C, hC, hb⟩ := card_divisors_pow_subpolynomial 2 hη
  refine ⟨C, hC, ?_⟩
  intro q hq
  have hcount : 3 ^ q.primeFactors.card ≤ q.divisors.card ^ 2 := by
    calc
      _ ≤ 4 ^ q.primeFactors.card := Nat.pow_le_pow_left (by decide : 3 ≤ 4) _
      _ = (2 ^ q.primeFactors.card) ^ 2 := by
        rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]
        rfl
      _ ≤ _ := Nat.pow_le_pow_left (by
        simpa only [Finset.card_powerset] using
          primeFactors_powerset_card_le_divisors hq.ne') 2
  exact (show ((3 ^ q.primeFactors.card : ℕ) : ℝ) ≤
    (q.divisors.card : ℝ) ^ 2 by exact_mod_cast hcount).trans (hb q hq)

theorem lifted_cube_L_moment_fiber_bound {q ℓ : ℕ} [NeZero q] [NeZero ℓ]
    (hq : q ∣ ℓ) (s : Finset (DirichletCharacter ℂ q))
    (ξ : DirichletCharacter ℂ ℓ) (T : ℝ) :
    (∑ χ ∈ s, ∫ t : ℝ in Set.Icc (-T) T,
      ‖dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) t‖ ^ 2) ≤
      (3 ^ q.primeFactors.card : ℕ) *
        ∑ ρ : DirichletCharacter ℂ ℓ, ∫ t : ℝ in Set.Icc (-T) T,
          ‖dirichletCriticalL ρ t‖ ^ 2 := by
  apply dirichletCriticalL_fiber_moment
  intro ρ
  exact_mod_cast lifted_inverse_cube_twist_fiber_card_le hq s ξ ρ

/-- The constant is chosen before the modulus, lifted modulus, family,
twist and integration range. A family excluding the principal character
is obtained simply by choosing the finite set `s` accordingly. -/
theorem lifted_cube_L_mean_square (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ],
      ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      ∀ T : ℝ, 1 ≤ T →
      (∑ χ ∈ s, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) t‖ ^ 2) ≤
        C * ((q : ℝ) * T) ^ (1 + η) := by
  have hδ : 0 < η / 2 := by linarith
  obtain ⟨C₁, hC₁, hmean⟩ := hMS (η / 2) hδ
  obtain ⟨C₂, hC₂, hfiber⟩ := three_pow_primeFactors_card_subpolynomial hδ
  refine ⟨C₂ * C₁ * (c₀ : ℝ) ^ (1 + η / 2), by positivity, ?_⟩
  intro q ℓ _ _ hq hℓ s ξ T hT
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hc₀pos : (0 : ℝ) < c₀ := Nat.cast_pos.mpr hc₀
  have hqT : (q : ℝ) ≤ q * T := by nlinarith
  have hℓT : (ℓ : ℝ) * T ≤ (c₀ : ℝ) * ((q : ℝ) * T) := by
    have hℓ' : (ℓ : ℝ) ≤ (c₀ : ℝ) * q := by exact_mod_cast hℓ
    nlinarith
  have hsum : (0 : ℝ) ≤ ∑ ρ : DirichletCharacter ℂ ℓ,
      ∫ t : ℝ in Set.Icc (-T) T, ‖dirichletCriticalL ρ t‖ ^ 2 := by
    exact sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  calc
    _ ≤ ((3 ^ q.primeFactors.card : ℕ) : ℝ) *
        ∑ ρ : DirichletCharacter ℂ ℓ, ∫ t : ℝ in Set.Icc (-T) T,
          ‖dirichletCriticalL ρ t‖ ^ 2 :=
      lifted_cube_L_moment_fiber_bound hq s ξ T
    _ ≤ (C₂ * (q : ℝ) ^ (η / 2)) *
        (C₁ * ((ℓ : ℝ) * T) ^ (1 + η / 2)) :=
      mul_le_mul (hfiber q (Nat.pos_of_ne_zero (NeZero.ne q)))
        (hmean ℓ T hT) hsum (by positivity)
    _ ≤ (C₂ * ((q : ℝ) * T) ^ (η / 2)) *
        (C₁ * ((c₀ : ℝ) * ((q : ℝ) * T)) ^ (1 + η / 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hqpos.le hqT hδ.le) hC₂.le
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hℓT (by linarith)) hC₁.le
      · positivity
      · positivity
    _ = _ := by
      rw [Real.mul_rpow hc₀pos.le (mul_pos hqpos hTpos).le]
      have he : ((q : ℝ) * T) ^ (η / 2) *
          ((q : ℝ) * T) ^ (1 + η / 2) = ((q : ℝ) * T) ^ (1 + η) := by
        rw [← Real.rpow_add (mul_pos hqpos hTpos)]
        congr 1
        ring
      calc
        _ = (C₂ * C₁ * (c₀ : ℝ) ^ (1 + η / 2)) *
            (((q : ℝ) * T) ^ (η / 2) * ((q : ℝ) * T) ^ (1 + η / 2)) := by ring
        _ = _ := by rw [he]

end EllipticFirstMoment
