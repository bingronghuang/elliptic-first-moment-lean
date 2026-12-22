import EllipticFirstMoment.RawNonprincipalMellinIdentity

set_option autoImplicit false

/-!
# Finite character sums inside the actual iterated Mellin integral

Each inner row is integrable by the proved cubic vertical bound and
holomorphy. The existing outer-integrability theorem then justifies both
finite-sum interchanges. The original coprimality filter, coefficient,
signed phase and scale remain in `rawSignedCharacterMellinRow`.

The kernel proposition remains explicit. No mean-square bound, joint
integrability premise or interchange identity is supplied as an input.
The integral order is t₂ outside and t₁ inside throughout.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

/-- For every fixed outer frequency, the actual nonprincipal inner row
is integrable. Its majorant may depend on the character and that frequency. -/
theorem rawSignedCharacterMellinRow_inner_integrable
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (hχ : χ ∈ rawNonprincipalMellinCharacters q m ξ)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ) (t₂ : ℝ) :
    Integrable (fun t₁ : ℝ =>
      rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁) := by
  let ν : DirichletCharacter ℂ (q.lcm m) :=
    (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ
  have hν : ν ≠ 1 := (Finset.mem_filter.mp hχ).2
  let F : ℝ × ℝ → ℂ := RawDyadic.amplitude w X Y κ (ε : ℝ) εK
  have hF : ContDiff ℝ ∞ F := RawDyadic.amplitude_contDiff w X Y κ (ε : ℝ) εK
  have hs : SupportedInPositiveBox 4 F := by
    simpa only [F, SupportedInPositiveBox, one_div] using
      RawDyadic.amplitude_support_subset_positiveBoxFour w X Y κ (ε : ℝ) εK
  have hU : 0 < H / (D : ℝ) := div_pos hH (Nat.cast_pos.mpr hD)
  have hβ : rawSignedPhaseDenominator Q D ε ≠ 0 :=
    rawSignedPhaseDenominator_ne_zero hQ hD hε
  let s₂ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I
  let d₂ : ℂ := dirichletPolynomial χ (RawMellin.commonCoefficient b k ψ)
    (R.filter (fun r => r.Coprime Q)) s₂
  have hf : Differentiable ℂ (fun s₁ : ℂ => ν.LFunction s₁ *
      (d₂ * youngCubicMellinKernel F (H / (D : ℝ)) P
        (rawSignedPhaseDenominator Q D ε) s₁ s₂)) :=
    (DirichletCharacter.differentiable_LFunction hν).mul
      ((youngCubicMellinKernel_differentiable_first
        (by norm_num : (0 : ℝ) < 4) hU hP hF.continuous hs
        (rawSignedPhaseDenominator Q D ε) hβ s₂).const_mul d₂)
  obtain ⟨C, hC, hb⟩ := youngCubic_nonprincipal_exists_cubic_bound hYoung
    (by norm_num : (1 : ℝ) < 4) F hF hs hU hP
    (rawSignedPhaseDenominator Q D ε) hβ ν hν
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (1 / 2) t₂ d₂
  have hint : Integrable (fun t₁ : ℝ =>
      ν.LFunction (((1 / 2 : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I) *
        (d₂ * youngCubicMellinKernel F (H / (D : ℝ)) P
          (rawSignedPhaseDenominator Q D ε)
          (((1 / 2 : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I) s₂)) := by
    apply vertical_integrable_of_transverse_bound hf.continuous
      (σ := (1 / 2 : ℝ)) (C := C)
    intro t₁
    calc
      _ ≤ C / (1 + |t₁|) ^ 3 := hb (1 / 2) ⟨le_rfl, le_rfl⟩ t₁
      _ ≤ C / (1 + |t₁|) ^ 2 := by
        apply div_le_div_of_nonneg_left hC.le (by positivity)
        exact pow_le_pow_right₀
          (by linarith [abs_nonneg t₁] : 1 ≤ 1 + |t₁|) (by decide : (2 : ℕ) ≤ 3)
      _ = C * RawMellin.transverseWeight t₁ := by
        rw [transverseWeight_eq_inv_sq, div_eq_mul_inv]
  simpa only [rawSignedCharacterMellinRow, ν, F, d₂, s₂, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hint

/-- Both finite-sum interchanges use the proved integrability of the
individual rows. No exchange of the two infinite integration variables occurs. -/
theorem rawSignedCharacterMellinRow_weighted_iterated_integral
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ)
    (s : Finset (DirichletCharacter ℂ q))
    (hs : ∀ χ ∈ s, χ ∈ rawNonprincipalMellinCharacters q m ξ)
    (weight : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ s, weight χ * (∫ t₂ : ℝ, ∫ t₁ : ℝ,
      rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) =
      ∫ t₂ : ℝ, ∫ t₁ : ℝ, ∑ χ ∈ s, weight χ *
        rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁ := by
  let f : DirichletCharacter ℂ q → ℝ → ℝ → ℂ := fun χ t₂ t₁ =>
    rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁
  have hinner (χ : DirichletCharacter ℂ q) (hχ : χ ∈ s) (t₂ : ℝ) :
      Integrable (fun t₁ : ℝ => weight χ * f χ t₂ t₁) :=
    (rawSignedCharacterMellinRow_inner_integrable hYoung w X Y κ εK hH hP
      χ ξ (hs χ hχ) ψ Q D hQ hD k hε R b t₂).const_mul (weight χ)
  have houter (χ : DirichletCharacter ℂ q) (hχ : χ ∈ s) :
      Integrable (fun t₂ : ℝ => weight χ * (∫ t₁ : ℝ, f χ t₂ t₁)) :=
    (rawSignedCharacterMellinRow_outer_integrable hYoung w X Y κ εK hH hP
      χ ξ (hs χ hχ) ψ Q D hQ hD k hε R b).const_mul (weight χ)
  change (∑ χ ∈ s, weight χ * (∫ t₂ : ℝ, ∫ t₁ : ℝ, f χ t₂ t₁)) =
    ∫ t₂ : ℝ, ∫ t₁ : ℝ, ∑ χ ∈ s, weight χ * f χ t₂ t₁
  calc
    _ = ∫ t₂ : ℝ, ∑ χ ∈ s, weight χ * (∫ t₁ : ℝ, f χ t₂ t₁) := by
      rw [integral_finsetSum s houter]
      apply Finset.sum_congr rfl
      intro χ _
      exact (integral_const_mul (weight χ) (fun t₂ : ℝ => ∫ t₁ : ℝ, f χ t₂ t₁)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t₂ => by
        change (∑ χ ∈ s, weight χ * (∫ t₁ : ℝ, f χ t₂ t₁)) =
          ∫ t₁ : ℝ, ∑ χ ∈ s, weight χ * f χ t₂ t₁
        rw [integral_finsetSum s (fun χ hχ => hinner χ hχ t₂)]
        apply Finset.sum_congr rfl
        intro χ _
        exact (integral_const_mul (weight χ) (f χ t₂)).symm)

/-- The exact complete finite lattice sums, with arbitrary constant complex
weights on a finite nonprincipal fiber, share one iterated Mellin integral. -/
theorem rawSignedCharacterLatticeSum_complete_weighted_eq_mellin
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ)
    (s : Finset (DirichletCharacter ℂ q))
    (hs : ∀ χ ∈ s, χ ∈ rawNonprincipalMellinCharacters q m ξ)
    (weight : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ s, weight χ *
      rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b) =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t₂ : ℝ, ∫ t₁ : ℝ, ∑ χ ∈ s, weight χ *
          rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) := by
  calc
    _ = ∑ χ ∈ s, weight χ *
        (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
          (∫ t₂ : ℝ, ∫ t₁ : ℝ,
            rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [rawSignedCharacterLatticeSum_complete_eq_mellin hYoung w X Y κ εK hH hP
        χ ξ (hs χ hχ) ψ Q D hQ hD k hε R b]
    _ = (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∑ χ ∈ s, weight χ * (∫ t₂ : ℝ, ∫ t₁ : ℝ,
          rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁))) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      exact mul_smul_comm _ _ _
    _ = _ := by
      rw [rawSignedCharacterMellinRow_weighted_iterated_integral hYoung w X Y κ εK
        hH hP ξ ψ Q D hQ hD k hε R b s hs weight]

/-- The original signed character and Gauss weight on the entire actual
nonprincipal fiber. The residue is d₀³/d with d₀ = cubeDivisorRoot d. -/
theorem rawSignedCharacterLatticeSum_complete_original_weight_eq_mellin
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (d e : ℕ) (R : Finset ℕ) (b : ℕ → ℂ) :
    (∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
      (RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b) =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t₂ : ℝ, ∫ t₁ : ℝ,
          ∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
            (RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
              (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
            rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) :=
  rawSignedCharacterLatticeSum_complete_weighted_eq_mellin hYoung w X Y κ εK hH hP
    ξ ψ Q D hQ hD k hε R b (rawNonprincipalMellinCharacters q m ξ)
    (fun _ hχ => hχ)
    (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
      (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)))

#print axioms rawSignedCharacterMellinRow_inner_integrable
#print axioms rawSignedCharacterMellinRow_weighted_iterated_integral
#print axioms rawSignedCharacterLatticeSum_complete_weighted_eq_mellin
#print axioms rawSignedCharacterLatticeSum_complete_original_weight_eq_mellin

end EllipticFirstMoment
