import EllipticFirstMoment.RawDyadicAmplitudeDerivatives
import EllipticFirstMoment.RawMellinCubicApplication

set_option autoImplicit false

/-!
# The Mellin kernel of the actual raw dyadic amplitude

The pure named Young input first selects the finite derivative order.
The proved derivative bound of the actual amplitude then supplies the
required scalar M, with a finite input Schwartz seminorm and decay in
1+X+Y. No derivative bound or kernel bound is supplied by the caller.

YoungCubicMellinKernelInput remains an explicit analytic input, with its
source and exact central-line formulation recorded in YoungCubicMellinKernel.
The final joint integral theorem also retains DirichletMeanSquareInput and
applies RawMellinCubicApplication directly. It introduces no new large-sieve
or contour input and does not perform Mellin inversion or a contour shift.
-/

namespace EllipticFirstMoment.RawDyadic

open MeasureTheory Set
open scoped SchwartzMap ContDiff BigOperators

theorem amplitude_supportedInPositiveBox_four
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    SupportedInPositiveBox 4 (amplitude w X Y κ εH εK) := by
  simpa only [SupportedInPositiveBox, one_div] using
    amplitude_support_subset_positiveBoxFour w X Y κ εH εK

/-- The genuine ordinary double Mellin integral with the actual amplitude. -/
noncomputable def actualMellinKernel (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y κ εH εK U V : ℝ) (q : ℚ) (s₁ s₂ : ℂ) : ℂ :=
  youngCubicMellinKernel (amplitude w X Y κ εH εK) U V q s₁ s₂

/-- Measurability uses only the actual smooth amplitude, independently of
the Young decay input and without positivity restrictions on the parameters. -/
theorem actualMellinKernel_stronglyMeasurable
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK U V : ℝ) (q : ℚ) (σ₁ σ₂ : ℝ) :
    StronglyMeasurable (fun t : ℝ × ℝ => actualMellinKernel w X Y κ εH εK U V q
      ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
      ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) := by
  exact youngCubicMellinKernel_stronglyMeasurable (amplitude w X Y κ εH εK)
    (amplitude_contDiff w X Y κ εH εK).continuous U V q σ₁ σ₂

/-- The full pointwise bound for the actual kernel. The derivative order
is chosen by Young before the amplitude seminorm family is selected. -/
theorem actualMellinKernel_bound (hYoung : YoungCubicMellinKernelInput)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (J : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ U V : ℝ, 0 < U → 0 < V →
      ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        ‖actualMellinKernel w X Y κ εH εK U V q
          ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * Real.sqrt (U * V) *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
              (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := by
  obtain ⟨N, C_Y, hC_Y, hKernel⟩ := hYoung η 4 hη hη₁ (by norm_num)
  obtain ⟨S, C_A, hC_A, hAmplitude⟩ := amplitude_derivatives_decay N J
  refine ⟨S, C_Y * C_A, mul_pos hC_Y hC_A, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV q hq t₁ t₂
  let M : ℝ := C_A * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ J
  have hM : 0 ≤ M := by
    exact div_nonneg (mul_nonneg hC_A.le (apply_nonneg _ _)) (by positivity)
  have hderiv : ∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z‖ ≤ M :=
    hAmplitude X Y κ εH εK hX hY hκ hεH hεK w
  have hb := hKernel (amplitude w X Y κ εH εK)
    (amplitude_contDiff w X Y κ εH εK)
    (amplitude_supportedInPositiveBox_four w X Y κ εH εK)
    M hM hderiv U V hU hV q hq t₁ t₂
  calc
    _ ≤ C_Y * M * Real.sqrt U * Real.sqrt V *
        (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
          (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := hb
    _ = _ := by
      rw [Real.sqrt_mul hU.le]
      dsimp only [M]
      ring

/-- The existing mixed vertical integral applied to the actual kernel.
All amplitude regularity, support and derivative conditions are discharged;
the Young and Dirichlet mean-square inputs remain explicitly named. -/
theorem actualMellinKernel_vertical_bound
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ U V : ℝ, 0 < U → 0 < V →
      ∀ phaseDenom : ℚ, phaseDenom ≠ 0 →
      ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ], ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ P : ℝ, 1 ≤ P → ∀ ns : Finset ℕ,
        (∀ n ∈ ns, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, (∀ n ∈ ns, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ divisorPower) →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      Integrable (fun z : ℝ × ℝ =>
        actualMellinKernel w X Y κ εH εK U V phaseDenom
          ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I) *
        ∑ χ ∈ s, (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
        (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ,
        actualMellinKernel w X Y κ εH εK U V phaseDenom
          ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I) *
        ∑ χ ∈ s, (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
        ∂(volume.prod volume)‖ ≤
        (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ J) * Real.sqrt (U * V) *
          (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
          Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := by
  obtain ⟨N, C_V, hC_V, hVertical⟩ := raw_actual_cubic_mellin_vertical_bound
    hYoung hMS c₀ hc₀ divisorPower hδ hδ₁ (by norm_num : (1 : ℝ) < 4)
  obtain ⟨S, C_A, hC_A, hAmplitude⟩ := amplitude_derivatives_decay N J
  refine ⟨S, C_V * C_A, mul_pos hC_V hC_A, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV phaseDenom hphase
    q ℓ _ _ hq hℓ P hP ns hns a ha s ξ
  let M : ℝ := C_A * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ J
  have hM : 0 ≤ M := by
    exact div_nonneg (mul_nonneg hC_A.le (apply_nonneg _ _)) (by positivity)
  have hderiv : ∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z‖ ≤ M :=
    hAmplitude X Y κ εH εK hX hY hκ hεH hεK w
  obtain ⟨hInt, hBound⟩ := hVertical (amplitude w X Y κ εH εK)
    (amplitude_contDiff w X Y κ εH εK)
    (amplitude_supportedInPositiveBox_four w X Y κ εH εK) M hM hderiv
    U V hU hV phaseDenom hphase q ℓ hq hℓ P hP ns hns a ha s ξ
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ C_V * M * Real.sqrt U * Real.sqrt V *
        (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
          Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := hBound
    _ = _ := by
      rw [Real.sqrt_mul hU.le]
      dsimp only [M]
      ring

#print axioms amplitude_supportedInPositiveBox_four
#print axioms actualMellinKernel
#print axioms actualMellinKernel_stronglyMeasurable
#print axioms actualMellinKernel_bound
#print axioms actualMellinKernel_vertical_bound

end EllipticFirstMoment.RawDyadic
