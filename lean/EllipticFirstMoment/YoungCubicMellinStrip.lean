import EllipticFirstMoment.MellinReweightBounds

set_option autoImplicit false

/-!
# A fixed wider Mellin strip from the central-line pure kernel input

No wider-strip assertion is built into the upstream proposition. The
real parts are absorbed into the actual supported amplitude, whose
finite derivative bounds were proved uniformly on compact parameter
rectangles. The external scale factors are then recombined exactly.

This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open Set
open scoped ContDiff

theorem norm_exp_log_real_mul {U : ℝ} (hU : 0 < U) (a : ℝ) :
    ‖Complex.exp ((Real.log U : ℂ) * (a : ℂ))‖ = U ^ a := by
  simp [Complex.norm_exp, Real.rpow_def_of_pos hU]

theorem rpow_shift_mul_sqrt {U : ℝ} (hU : 0 < U) (σ : ℝ) :
    U ^ (σ - 1 / 2) * Real.sqrt U = U ^ σ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU]
  congr 1
  ring

/-- The only external analytic premise is the central-line Young input.
The constant is uniform over all real parts in the stated fixed intervals,
all amplitudes satisfying the same finite derivative bound, all positive
scales, all nonzero rational phase parameters and all vertical frequencies. -/
theorem youngCubicMellinKernel_fixed_strip_bound
    (hYoung : YoungCubicMellinKernelInput) {η L : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hL : 1 < L)
    (a₀ a₁ b₀ b₁ : ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 →
      ∀ σ₁ ∈ Icc a₀ a₁, ∀ σ₂ ∈ Icc b₀ b₁, ∀ t₁ t₂ : ℝ,
        ‖youngCubicMellinKernel F U V q
          ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
          ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          C * M * U ^ σ₁ * V ^ σ₂ *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
              (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := by
  obtain ⟨N, C₀, hC₀, hcentral⟩ := hYoung η L hη hη₁ hL
  have hLpos : 0 < L := zero_lt_one.trans hL
  obtain ⟨Cw, hCw, hweight⟩ := mellinReweightedAmplitude_uniform_derivatives hLpos
    (a₀ - 1 / 2) (a₁ - 1 / 2) (b₀ - 1 / 2) (b₁ - 1 / 2) N
  refine ⟨N, C₀ * Cw, mul_pos hC₀ hCw, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q hq σ₁ hσ₁ σ₂ hσ₂ t₁ t₂
  let a : ℝ := σ₁ - 1 / 2
  let b : ℝ := σ₂ - 1 / 2
  let G := mellinReweightedAmplitude F (a : ℂ) (b : ℂ)
  have ha : a ∈ Icc (a₀ - 1 / 2) (a₁ - 1 / 2) := by
    dsimp [a]
    exact ⟨sub_le_sub_right hσ₁.1 _, sub_le_sub_right hσ₁.2 _⟩
  have hb : b ∈ Icc (b₀ - 1 / 2) (b₁ - 1 / 2) := by
    dsimp [b]
    exact ⟨sub_le_sub_right hσ₂.1 _, sub_le_sub_right hσ₂.2 _⟩
  have hG : ContDiff ℝ ∞ G := mellinReweightedAmplitude_contDiff hLpos hF hsupport _ _
  have hGsupp : SupportedInPositiveBox L G := mellinReweightedAmplitude_supported hsupport _ _
  have hGderiv (n : ℕ) (hn : n ≤ N) (z : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n G z‖ ≤ Cw * M :=
    hweight F hF hsupport M hM hderiv a ha b hb n hn z
  have hbase := hcentral G hG hGsupp (Cw * M) (mul_nonneg hCw.le hM)
    hGderiv U V hU hV q hq t₁ t₂
  have hs₁ : ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I) + (a : ℂ) =
      (σ₁ : ℂ) + (t₁ : ℂ) * Complex.I := by
    dsimp [a]
    push_cast
    ring
  have hs₂ : ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) + (b : ℂ) =
      (σ₂ : ℂ) + (t₂ : ℂ) * Complex.I := by
    dsimp [b]
    push_cast
    ring
  have hshift := youngCubicMellinKernel_shift F hU hV q
    ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
    ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) (a : ℂ) (b : ℂ)
  rw [hs₁, hs₂] at hshift
  calc
    _ = (U ^ a * V ^ b) *
        ‖youngCubicMellinKernel G U V q
          ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ := by
      rw [hshift, norm_mul, norm_mul,
        norm_exp_log_real_mul hU, norm_exp_log_real_mul hV]
    _ ≤ (U ^ a * V ^ b) *
        (C₀ * (Cw * M) * Real.sqrt U * Real.sqrt V *
          (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
            (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (C₀ * Cw) * M * (U ^ a * Real.sqrt U) * (V ^ b * Real.sqrt V) *
          (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
            (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := by ring
    _ = _ := by
      dsimp [a, b]
      rw [rpow_shift_mul_sqrt hU, rpow_shift_mul_sqrt hV]

#print axioms norm_exp_log_real_mul
#print axioms rpow_shift_mul_sqrt
#print axioms youngCubicMellinKernel_fixed_strip_bound

end EllipticFirstMoment
