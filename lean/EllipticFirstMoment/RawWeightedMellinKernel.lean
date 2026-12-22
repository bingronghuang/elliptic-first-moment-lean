import EllipticFirstMoment.RawActualMellinKernel
import EllipticFirstMoment.RawSignedCharacterWeight

set_option autoImplicit false

/-!
# Character constants in the actual central-line Mellin integral

A character-dependent constant of norm at most one is included in the
finite character sum. The proof applies the proved finite weighted
Cauchy--Schwarz inequality to the actual Gauss weights. No new integral
estimate, large-sieve input or mean-square input is assumed.

The actual dyadic kernel supplies its own measurability and pointwise
bound. YoungCubicMellinKernelInput and DirichletMeanSquareInput remain
explicit inputs. The joint integrability proved here gives both orders
of Fubini's identity, including the outer-t₂ / inner-t₁ order needed by
the shifted formula.

This module does not identify the original finite raw block with these
integrals, perform Mellin inversion, or prove a contour-shift theorem.
In particular, no original-block equality is introduced as an input.
This new source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped BigOperators Classical SchwartzMap ContDiff

namespace RawMellin

/-- The symmetric Fubini bridge is applied only after joint integrability
has been established. Both functions obtained by the inner integration
are integrable. -/
theorem central_integral_bridge {G : ℝ × ℝ → ℂ}
    (hG : Integrable G (volume.prod volume)) :
    Integrable (fun t₁ : ℝ => ∫ t₂ : ℝ, G (t₁, t₂)) ∧
    Integrable (fun t₂ : ℝ => ∫ t₁ : ℝ, G (t₁, t₂)) ∧
    (∫ z : ℝ × ℝ, G z ∂(volume.prod volume)) =
      (∫ t₁ : ℝ, ∫ t₂ : ℝ, G (t₁, t₂)) ∧
    (∫ z : ℝ × ℝ, G z ∂(volume.prod volume)) =
      (∫ t₂ : ℝ, ∫ t₁ : ℝ, G (t₁, t₂)) :=
  ⟨hG.integral_prod_left, hG.integral_prod_right,
    integral_prod G hG, integral_prod_symm G hG⟩

end RawMellin

/-- Bounded character constants preserve the proved mixed vertical estimate.
The constant C is selected before λ, the finite character set and the kernel.
The λ-dependent weights enter finite Cauchy--Schwarz directly. -/
theorem raw_weighted_mellin_vertical_bound (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ],
      ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q → ∀ P : ℝ, 1 ≤ P →
      ∀ ns : Finset ℕ, (∀ n ∈ ns, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, (∀ n ∈ ns, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ k) →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      ∀ weight : DirichletCharacter ℂ q → ℂ, (∀ χ ∈ s, ‖weight χ‖ ≤ 1) →
      ∀ kernel : ℝ × ℝ → ℂ, AEStronglyMeasurable kernel (volume.prod volume) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : ℝ × ℝ, ‖kernel z‖ ≤ M * (1 + |z.1|) ^ (-1 - 2 * δ) *
        RawMellin.transverseWeight (z.1 / 3 + z.2)) →
      Integrable (fun z : ℝ × ℝ => kernel z * ∑ χ ∈ s,
        (weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
        (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ, kernel z * ∑ χ ∈ s,
        (weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
        ∂(volume.prod volume)‖ ≤
        C * M * Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := by
  obtain ⟨C_L, hC_L, hL⟩ := lifted_cube_L_weighted_integral_sqrt_moment hMS c₀ hc₀ hδ
  obtain ⟨C_D, hC_D, hD⟩ := dirichletPolynomial_divisor_moment k
    (show 0 < 2 * δ by linarith)
  obtain ⟨C_G, hC_G, hGauss⟩ := dirichlet_gauss_weight_subpolynomial hδ
  refine ⟨10 * C_G * Real.sqrt C_D * C_L, by positivity, ?_⟩
  intro q ℓ _ _ hq hℓ P hP ns hns a ha s ξ weight hweightNorm kernel hkernel M hM hkernelBound
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hPpos : 0 < P := by linarith
  let ρ (χ : DirichletCharacter ℂ q) :=
    (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ
  let S : ℝ × ℝ → ℂ := fun z => ∑ χ ∈ s,
    (weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      dirichletCriticalL (ρ χ) z.1 *
      dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
  let F : ℝ → ℝ := fun t => (1 + |t|) ^ (-1 - 2 * δ) *
    Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) t‖ ^ 2)
  have hF : Continuous F := (WeightedVertical.continuous_weight (-1 - 2 * δ)).mul
    (continuous_finsetSum s (fun χ _ => (dirichletCriticalL_continuous (ρ χ)).norm.pow 2)).sqrt
  have hF₀ (t : ℝ) : 0 ≤ F t :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  have hFInt : Integrable F := (hL q ℓ hq hℓ s ξ).1
  have hFBound : (∫ t : ℝ, F t) ≤ C_L * (q : ℝ) ^ (1 / 2 + δ) :=
    (hL q ℓ hq hℓ s ξ).2
  have hS : Continuous S := by
    apply continuous_finsetSum
    intro χ hχ
    exact (continuous_const.mul
      ((dirichletCriticalL_continuous (ρ χ)).comp continuous_fst)).mul
      ((dirichletPolynomial_vertical_continuous χ a ns (1 / 2)).comp continuous_snd)
  have hDPsquare : P ^ (2 * δ) = (P ^ δ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hPpos.le]
    congr 1
    norm_num <;> ring
  have hDPsqrt : Real.sqrt (C_D * ((q : ℝ) + P) * P ^ (2 * δ)) =
      Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_D.le, hDPsquare,
      Real.sqrt_sq (Real.rpow_nonneg hPpos.le _)]
  have hSbound (z : ℝ × ℝ) : ‖S z‖ ≤
      (C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
        Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) z.1‖ ^ 2) *
        (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ) := by
    have hDsub : (∑ χ ∈ s,
        ‖dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2) ≤
        C_D * ((q : ℝ) + P) * P ^ (2 * δ) := by
      calc
        _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun χ _ _ => sq_nonneg _)
        _ ≤ _ := hD q P hP ns hns a ha _ (by simp)
    have hweight (χ : DirichletCharacter ℂ q) (hχ : χ ∈ s) :
        ‖weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))‖ ≤
          C_G * (q : ℝ) ^ (-1 / 2 + δ) := by
      calc
        _ = ‖weight χ‖ * ‖gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)‖ := norm_mul _ _
        _ ≤ 1 * ‖gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (hweightNorm χ hχ) (norm_nonneg _)
        _ = ‖gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)‖ := one_mul _
        _ ≤ C_G * (q : ℝ) ^ (-1 / 2 + δ) := by
          simpa only [norm_div, Complex.norm_natCast] using hGauss q χ
    have h := RawMellin.norm_sum_weighted_products_le s
      (fun χ => weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)))
      (fun χ => dirichletCriticalL (ρ χ) z.1)
      (fun χ => dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
      (show 0 ≤ C_G * (q : ℝ) ^ (-1 / 2 + δ) by positivity) hweight hDsub
    simpa only [hDPsqrt] using h
  let A : ℝ := M * (C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
    (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (z : ℝ × ℝ) :
      ‖kernel z * S z‖ ≤ A * F z.1 * RawMellin.transverseWeight (z.1 / 3 + z.2) := by
    calc
      _ = ‖kernel z‖ * ‖S z‖ := norm_mul _ _
      _ ≤ (M * (1 + |z.1|) ^ (-1 - 2 * δ) *
            RawMellin.transverseWeight (z.1 / 3 + z.2)) *
          ((C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
            Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) z.1‖ ^ 2) *
            (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ)) :=
        mul_le_mul (hkernelBound z) (hSbound z) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))
            (RawMellin.transverseWeight_nonneg _))
      _ = _ := by dsimp [A, F]; ring
  obtain ⟨hInt, hIntegral⟩ := RawMellin.integral_le_of_transverse_majorant
    hF hF₀ hFInt (hkernel.mul hS.aestronglyMeasurable) hA hpoint
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ 10 * A * ∫ t : ℝ, F t := hIntegral
    _ ≤ 10 * A * (C_L * (q : ℝ) ^ (1 / 2 + δ)) :=
      mul_le_mul_of_nonneg_left hFBound (by positivity)
    _ = (10 * C_G * Real.sqrt C_D * C_L) * M * Real.sqrt ((q : ℝ) + P) *
        ((q : ℝ) ^ (-1 / 2 + δ) * (q : ℝ) ^ (1 / 2 + δ)) * P ^ δ := by
      dsimp [A]
      ring
    _ = _ := by
      rw [← Real.rpow_add hqpos]
      have he : (-1 / 2 + δ) + (1 / 2 + δ) = 2 * δ := by ring
      rw [he]


namespace RawDyadic

/-- The actual kernel and the finite weighted character sum on the two
central lines. The constant λ is allowed to depend on χ, not on z. -/
noncomputable def weightedActualMellinIntegrand
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK U V : ℝ) (phaseDenom : ℚ)
    {q ℓ : ℕ} [NeZero q] [NeZero ℓ] (hq : q ∣ ℓ)
    (ns : Finset ℕ) (a : ℕ → ℂ)
    (s : Finset (DirichletCharacter ℂ q)) (ξ : DirichletCharacter ℂ ℓ)
    (weight : DirichletCharacter ℂ q → ℂ) (z : ℝ × ℝ) : ℂ :=
  actualMellinKernel w X Y κ εH εK U V phaseDenom
    ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
    ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I) *
  ∑ χ ∈ s, (weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
    dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
    dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)

/-- The actual weighted central integral, including both Fubini bridges.
The input Schwartz seminorm and constant are chosen before all scales,
moduli, finite sets and weights. The norm bound retains exactly the same
scale factors as the unweighted theorem.

Taking λ χ = RawMellin.signedCharacterWeight χ a₀ e ε_H is justified by
RawMellin.signedCharacterWeight_norm_le, without unit hypotheses. -/
theorem actualMellinKernel_weighted_vertical_bound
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
      ∀ weight : DirichletCharacter ℂ q → ℂ, (∀ χ ∈ s, ‖weight χ‖ ≤ 1) →
      let G := weightedActualMellinIntegrand w X Y κ εH εK U V phaseDenom
        hq ns a s ξ weight
      Integrable G (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ, G z ∂(volume.prod volume)‖ ≤
        (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ J) * Real.sqrt (U * V) *
          (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
          Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ ∧
      Integrable (fun t₁ : ℝ => ∫ t₂ : ℝ, G (t₁, t₂)) ∧
      Integrable (fun t₂ : ℝ => ∫ t₁ : ℝ, G (t₁, t₂)) ∧
      (∫ z : ℝ × ℝ, G z ∂(volume.prod volume)) =
        (∫ t₁ : ℝ, ∫ t₂ : ℝ, G (t₁, t₂)) ∧
      (∫ z : ℝ × ℝ, G z ∂(volume.prod volume)) =
        (∫ t₂ : ℝ, ∫ t₁ : ℝ, G (t₁, t₂)) := by
  obtain ⟨S, C_K, hC_K, hKernel⟩ := actualMellinKernel_bound
    hYoung (show 0 < 2 * δ by positivity) hδ₁ J
  obtain ⟨C_V, hC_V, hVertical⟩ :=
    raw_weighted_mellin_vertical_bound hMS c₀ hc₀ divisorPower hδ
  refine ⟨S, C_V * C_K, mul_pos hC_V hC_K, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV phaseDenom hphase
    q ℓ _ _ hq hℓ P hP ns hns a ha s ξ weight hweightNorm
  let M : ℝ :=
    (C_K * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ J) *
      Real.sqrt (U * V) *
      (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ)
  have hscale : 0 ≤
      C_K * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ J :=
    div_nonneg (mul_nonneg hC_K.le (apply_nonneg _ _)) (by positivity)
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg hscale (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
      actualMellinKernel w X Y κ εH εK U V phaseDenom
        ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)) (volume.prod volume) := by
    simpa using (actualMellinKernel_stronglyMeasurable w X Y κ εH εK U V phaseDenom
      (1 / 2) (1 / 2)).aestronglyMeasurable
  have hpoint (z : ℝ × ℝ) :
      ‖actualMellinKernel w X Y κ εH εK U V phaseDenom
        ((1 / 2 : ℂ) + (z.1 : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ≤
      M * (1 + |z.1|) ^ (-1 - 2 * δ) *
        RawMellin.transverseWeight (z.1 / 3 + z.2) :=
    hKernel X Y κ εH εK hX hY hκ hεH hεK w U V hU hV phaseDenom hphase z.1 z.2
  obtain ⟨hInt, hBound⟩ := hVertical q ℓ hq hℓ P hP ns hns a ha s ξ weight hweightNorm
    _ hmeas M hM hpoint
  refine ⟨hInt, ?_, RawMellin.central_integral_bridge hInt⟩
  calc
    _ ≤ C_V * M * Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := hBound
    _ = _ := by
      dsimp only [M]
      ring

end RawDyadic

#print axioms RawMellin.central_integral_bridge
#print axioms raw_weighted_mellin_vertical_bound
#print axioms RawDyadic.weightedActualMellinIntegrand
#print axioms RawDyadic.actualMellinKernel_weighted_vertical_bound

end EllipticFirstMoment

