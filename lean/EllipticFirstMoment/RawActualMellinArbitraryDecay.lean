import EllipticFirstMoment.YoungCubicArbitraryDecay
import EllipticFirstMoment.RawActualMellinKernel

set_option autoImplicit false

/-!
# Arbitrary decay of the actual raw dyadic Mellin kernel

The original amplitude is controlled through order K + max 1 J by a
finite input Schwartz seminorm, with independent spatial decay order B.
Both kernel estimates use this same amplitude and seminorm. All constants
are selected before the signs, scales, Schwartz weight and frequencies.
The far threshold depends only on the fixed support box L = 4.

No compact-kernel or Dirichlet mean-square proposition is a parameter.
Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.RawDyadic

open MeasureTheory Set
open scoped SchwartzMap ContDiff BigOperators

/-- The actual normalized amplitude supplies every derivative required by
arbitrary transverse decay and arbitrary longitudinal far decay. The
square-root estimate holds at every frequency, including the near region. -/
theorem actualMellinKernel_arbitrary_decay (J K B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C_s C_f : ℝ, 0 < C_s ∧ 0 < C_f ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ U V : ℝ, 0 < U → 0 < V →
      ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        (‖actualMellinKernel w X Y κ εH εK U V q
            ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
            ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          (C_s * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * Real.sqrt (U * V) /
              Real.sqrt (1 + U ^ 3 / (V * |(q : ℝ)|)) /
                (1 + |t₁ / 3 + t₂|) ^ K) ∧
        (6 * Real.exp (3 * YoungTransverse.horizontalRadius 4) * (1 + 2 * Real.pi) *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) < |t₁| →
          ‖actualMellinKernel w X Y κ εH εK U V q
              ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
              ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
            (C_f * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ B) * Real.sqrt (U * V) / |t₁| ^ J /
                (1 + |t₁ / 3 + t₂|) ^ K) := by
  obtain ⟨C_s, C_f, hC_s, hC_f, hKernel⟩ :=
    youngCubicMellinKernel_arbitrary_decay 4 (by norm_num) J K
  obtain ⟨S, C_A, hC_A, hAmplitude⟩ := amplitude_derivatives_decay (K + max 1 J) B
  refine ⟨S, C_s * C_A, C_f * C_A, mul_pos hC_s hC_A, mul_pos hC_f hC_A, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV q hq t₁ t₂
  let M : ℝ := C_A * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ B
  have hM : 0 ≤ M :=
    div_nonneg (mul_nonneg hC_A.le (apply_nonneg _ _)) (by positivity)
  have hderiv : ∀ n : ℕ, n ≤ K + max 1 J → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z‖ ≤ M :=
    hAmplitude X Y κ εH εK hX hY hκ hεH hεK w
  obtain ⟨hsqrt, hfar⟩ := hKernel (amplitude w X Y κ εH εK)
    (amplitude_contDiff w X Y κ εH εK)
    (amplitude_supportedInPositiveBox_four w X Y κ εH εK)
    M hM hderiv U V hU hV q hq t₁ t₂
  constructor
  · calc
      _ ≤ C_s * M * Real.sqrt U * Real.sqrt V /
          Real.sqrt (1 + U ^ 3 / (V * |(q : ℝ)|)) /
            (1 + |t₁ / 3 + t₂|) ^ K := hsqrt
      _ = _ := by
        rw [Real.sqrt_mul hU.le]
        dsimp only [M]
        ring
  · intro hfarRegion
    calc
      _ ≤ C_f * M * Real.sqrt U * Real.sqrt V / |t₁| ^ J /
          (1 + |t₁ / 3 + t₂|) ^ K := hfar hfarRegion
      _ = _ := by
        rw [Real.sqrt_mul hU.le]
        dsimp only [M]
        ring

#print axioms actualMellinKernel_arbitrary_decay

end EllipticFirstMoment.RawDyadic
