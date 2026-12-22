import EllipticFirstMoment.YoungCubicMellinKernel
import EllipticFirstMoment.RawMellinVerticalBound

set_option autoImplicit false

/-!
# Application of the pure cited kernel to the proved vertical integral

The kernel in this theorem is the actual double Mellin integral, rather
than an unspecified measurable function supplied with a desired bound.
Its measurability is proved in YoungCubicMellinKernel. The pure Young input
and the separately named Dirichlet mean-square input remain explicit.

This does not yet identify the actual dyadic amplitude from the original
raw coefficient sum, perform Mellin inversion, or move a contour. Those
are separate obligations. This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped ContDiff

theorem raw_actual_cubic_mellin_vertical_bound
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (k : ℕ) {δ L : ℝ}
    (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) (hL : 1 < L) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ phaseDenom : ℚ, phaseDenom ≠ 0 →
      ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ], ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ P : ℝ, 1 ≤ P → ∀ ns : Finset ℕ,
        (∀ n ∈ ns, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, (∀ n ∈ ns, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ k) →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      Integrable (fun z : ℝ × ℝ =>
        youngCubicMellinKernel F U V phaseDenom
          ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I) *
        ∑ χ ∈ s, (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
        (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ,
        youngCubicMellinKernel F U V phaseDenom
          ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I) *
        ∑ χ ∈ s, (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
        ∂(volume.prod volume)‖ ≤
        C * M * Real.sqrt U * Real.sqrt V *
          (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
          Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := by
  obtain ⟨N, C_K, hC_K, hKernel⟩ := hYoung (2 * δ) L (by positivity) hδ₁ hL
  obtain ⟨C_V, hC_V, hVertical⟩ := raw_mellin_vertical_bound hMS c₀ hc₀ k hδ
  refine ⟨N, C_V * C_K, mul_pos hC_V hC_K, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV phaseDenom hphase
    q ℓ _ _ hq hℓ P hP ns hns a ha s ξ
  let K : ℝ := C_K * M * Real.sqrt U * Real.sqrt V *
    (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
      youngCubicMellinKernel F U V phaseDenom
        ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)) (volume.prod volume) := by
    simpa using (youngCubicMellinKernel_stronglyMeasurable F hF.continuous
      U V phaseDenom (1 / 2) (1 / 2)).aestronglyMeasurable
  have hpoint (z : ℝ × ℝ) :
      ‖youngCubicMellinKernel F U V phaseDenom
        ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ≤
      K * (1 + |z.1|) ^ (-1 - 2 * δ) *
        RawMellin.transverseWeight (z.1 / 3 + z.2) := by
    exact hKernel F hF hsupport M hM hderiv U V hU hV phaseDenom hphase z.1 z.2
  obtain ⟨hInt, hBound⟩ := hVertical q ℓ hq hℓ P hP ns hns a ha s ξ
    _ hmeas K hK hpoint
  refine ⟨hInt, ?_⟩
  convert hBound using 1 <;> dsimp [K] <;> ring

#print axioms raw_actual_cubic_mellin_vertical_bound

end EllipticFirstMoment
