import EllipticFirstMoment.LogActualIndividualDual

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The individual logarithmic bound on the full actual compact family,
used for scaling factors v above the cutoff W. The signed dual and the
exact Euler deletion product remain on the two sides of the estimate.
Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_compact_twisted_deleted_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y R : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ R →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U L : ℝ,
      0 < U → 0 < L → L ≤ (2 * H) ^ B →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) →
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) *
          ((1 + Real.log (Real.log (2 * H))) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) := by
  obtain ⟨C₀, hC₀, hdual⟩ := actual_twisted_deleted_family_log_mean
    poisson hMS hH hMertens hGamma hFE hTw w hw hw0 hκ B
  obtain ⟨C₁, hC₁, hmass⟩ := compact_scaledModelWeight_mass_bound w w.continuous hc
  refine ⟨C₀ * (Real.sqrt C₁ + C₁), by positivity, ?_⟩
  intro H Y R hH2 hY hR s hs hweight d v hd hd24 hv6 hgood U L hU hL hLB hscale
  have hYpos : 0 < Y := by linarith
  let M := ∑ E ∈ s, (scaledModelWeight w Y E).re
  let P := (1 + Real.log (Real.log (2 * H))) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊)
  let Q := (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)
  have hM : M ≤ C₁ * Y ^ (5 / 6 : ℝ) := hmass Y (by linarith) s hweight
  have hYsqrt : Real.sqrt (Y ^ (5 / 6 : ℝ)) = Y ^ (5 / 12 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hYpos.le]
    norm_num
  have hsqrt : Real.sqrt M ≤ Real.sqrt C₁ * Y ^ (5 / 12 : ℝ) := by
    calc
      _ ≤ Real.sqrt (C₁ * Y ^ (5 / 6 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = _ := by rw [Real.sqrt_mul hC₁.le, hYsqrt]
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH2
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hYY : Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    congr 1 <;> norm_num
  have hmean : Real.sqrt M * Y ^ (5 / 12 : ℝ) * P + M * Q ≤
      (Real.sqrt C₁ + C₁) * Y ^ (5 / 6 : ℝ) * (P + Q) := by
    calc
      _ ≤ (Real.sqrt C₁ * Y ^ (5 / 12 : ℝ)) * Y ^ (5 / 12 : ℝ) * P +
          (C₁ * Y ^ (5 / 6 : ℝ)) * Q :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt (by positivity)) hP)
          (mul_le_mul_of_nonneg_right hM hQ)
      _ = Real.sqrt C₁ * (Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ)) * P +
          C₁ * Y ^ (5 / 6 : ℝ) * Q := by ring
      _ = Real.sqrt C₁ * Y ^ (5 / 6 : ℝ) * P + C₁ * Y ^ (5 / 6 : ℝ) * Q := by
        rw [hYY]
      _ ≤ _ := by
        have h₁ : 0 ≤ C₁ * Y ^ (5 / 6 : ℝ) * P := by positivity
        have h₂ : 0 ≤ Real.sqrt C₁ * Y ^ (5 / 6 : ℝ) * Q := by positivity
        apply sub_nonneg.mp
        convert add_nonneg h₁ h₂ using 1 <;> ring
  have hb := hdual H Y R hH2 hY hR s hs d v hd hd24 hv6 hgood U L hU hL hLB hscale
  dsimp only at hb
  calc
    _ ≤ C₀ * deletionWeightProduct v *
        (Real.sqrt M * Y ^ (5 / 12 : ℝ) * P + M * Q) := by
      convert hb using 1 <;> dsimp only [M, P, Q] <;> ring
    _ ≤ C₀ * deletionWeightProduct v *
        ((Real.sqrt C₁ + C₁) * Y ^ (5 / 6 : ℝ) * (P + Q)) :=
      mul_le_mul_of_nonneg_left hmean (mul_nonneg hC₀.le (deletionWeightProduct_nonneg v))
    _ = _ := by dsimp only [P, Q]; ring

theorem actual_compact_support_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ H U D R : ℝ,
      2 ≤ H → 0 < U → 0 < D → 2 ≤ R → K * H * D ^ 2 / U ≤ (2 * H) ^ B →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : Finset ℕ,
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let Y := H / (v : ℝ) ^ 12
      let L := (K * H * D ^ 2 / U) / (v : ℝ) ^ 10
      ‖∑ d ∈ P, ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v * (P.card : ℝ) * Y ^ (5 / 6 : ℝ) *
          ((1 + Real.log (Real.log (2 * H))) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) := by
  obtain ⟨K, hK, hlength⟩ := actualDeletedCovarianceTwistScale_on_support
    hcond w w.continuous hc
  obtain ⟨C, hC, hdual⟩ := actual_compact_twisted_deleted_log_mean
    poisson hMS hHasse hMertens hGamma hFE hTw w hw hw0 hc hκ B
  refine ⟨K, C, hK, hC, ?_⟩
  intro H U D R hH hU hD hR hKB v hv hv6 hY s hs hweight P hP
  dsimp only
  let Y := H / (v : ℝ) ^ 12
  let L := (K * H * D ^ 2 / U) / (v : ℝ) ^ 10
  let Q := (1 + Real.log (Real.log (2 * H))) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
    (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)
  have hHpos : 0 < H := by linarith
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLB : L ≤ (2 * H) ^ B :=
    (div_le_self (by positivity : 0 ≤ K * H * D ^ 2 / U) (one_le_pow₀ hv1)).trans hKB
  have hpoint (d : ℕ) (hdP : d ∈ P) :
      ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * Q := by
    let s₀ := s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L :=
      (hlength H U D hHpos hU hD v hv k hk d (hP d hdP).1.pos (hP d hdP).2.2
        E (hs E (hs₀ E hE).1).2 (hweight E (hs₀ E hE).1)).2
    exact hdual H Y R hH hY hR s₀ (fun E hE => hs E (hs₀ E hE).1)
      (fun E hE => hweight E (hs₀ E hE).1) d v (hP d hdP).1 (hP d hdP).2.1 hv6
      (fun E hE => (hs₀ E hE).2) U L hU hL hLB hscale
  calc
    _ ≤ ∑ d ∈ P, ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ P, C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * Q := Finset.sum_le_sum hpoint
    _ = (P.card : ℝ) * (C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * Q) := by simp
    _ = _ := by dsimp only [Y, L, Q]; ring

#print axioms actual_compact_twisted_deleted_log_mean
#print axioms actual_compact_support_prime_logarithmic

end EllipticFirstMoment
