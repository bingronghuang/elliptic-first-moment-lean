import EllipticFirstMoment.LogActualIndividualDual

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The actual large conductor-squareclass branch on the compact support.
All conductor lengths follow from the arithmetic conductor input and the
proved support geometry. The number of twists remains the cardinality
of the original prime set. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_largeConductor_support_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ H U D R T : ℝ,
      2 ≤ H → 0 < U → 0 < D → 2 ≤ R → 1 ≤ T →
      K * H * D ^ 2 / U ≤ (2 * H) ^ B →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      ∀ P : Finset ℕ,
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let Y := H / (v : ℝ) ^ 12
      let L := (K * H * D ^ 2 / U) / (v : ℝ) ^ 10
      let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
      ‖∑ d ∈ P, ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v * (P.card : ℝ) *
          (Real.sqrt Z * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            Z * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨K, hK, hlength⟩ := actualDeletedCovarianceTwistScale_on_support
    hcond w w.continuous hc
  obtain ⟨C, hC, hdual⟩ := actual_largeConductor_twisted_deleted_log_mean
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond w hw hw0 hc hκ B
  refine ⟨K, C, hK, hC, ?_⟩
  intro H U D R T hH hU hD hR hT hKB v hv hv6 hY s hs hweight hclass P hP
  dsimp only
  let Y := H / (v : ℝ) ^ 12
  let L := (K * H * D ^ 2 / U) / (v : ℝ) ^ 10
  let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
    Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
  let Q := Real.sqrt Z * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
    Z * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))
  have hHpos : 0 < H := by linarith
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLB : L ≤ (2 * H) ^ B :=
    (div_le_self (by positivity : 0 ≤ K * H * D ^ 2 / U) (one_le_pow₀ hv1)).trans hKB
  have hpoint (d : ℕ) (hdP : d ∈ P) :
      ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      C * deletionWeightProduct v * Q := by
    let s₀ := s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L :=
      (hlength H U D hHpos hU hD v hv k hk d (hP d hdP).1.pos (hP d hdP).2.2
        E (hs E (hs₀ E hE).1).2 (hweight E (hs₀ E hE).1)).2
    exact hdual H Y R T hH hY hR hT s₀ (fun E hE => hs E (hs₀ E hE).1)
      (fun E hE => hweight E (hs₀ E hE).1) (fun E hE => hclass E (hs₀ E hE).1)
      d v (hP d hdP).1 (hP d hdP).2.1 hv6 (fun E hE => (hs₀ E hE).2)
      U L hU hL hLB hscale
  calc
    _ ≤ ∑ d ∈ P, ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ P, C * deletionWeightProduct v * Q := Finset.sum_le_sum hpoint
    _ = (P.card : ℝ) * (C * deletionWeightProduct v * Q) := by simp
    _ = _ := by dsimp only [Y, L, Z, Q]; ring

#print axioms actual_largeConductor_support_prime_logarithmic

end EllipticFirstMoment
