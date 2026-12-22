import EllipticFirstMoment.LogActualLargeConductorSupport
import EllipticFirstMoment.LogIndividualParameters

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The logarithmic individual moment with the conductor tail used only
in the Cauchy factor. The exponentially truncated part uses the full
compact mass and retains an explicit H^(-1) saving. -/
theorem actual_largeConductor_prime_log_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C H₀ : ℝ, 0 < K ∧ 0 < C ∧ 2 ≤ H₀ ∧ ∀ H D T : ℝ, H₀ ≤ H →
      1 ≤ D → D ≤ H ^ (1 / 100000000 : ℝ) → 1 ≤ T →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
        H ^ (1 / 4000 : ℝ) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      ∀ P : Finset ℕ,
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let Y := H / (v : ℝ) ^ 12
      let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
      ‖∑ d ∈ P, ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * deletionWeightProduct v * (P.card : ℝ) *
          (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H +
            Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ)) := by
  obtain ⟨K, hK, hlength⟩ := actualDeletedCovarianceTwistScale_on_support
    hcond w w.continuous hc
  obtain ⟨C₀, hC₀, hdual⟩ := actual_twisted_deleted_family_log_mean
    poisson hMS hHasse hMertens hGamma hFE hTw w hw hw0
    (κ := 1 / 100000) (by norm_num) 2
  obtain ⟨C₁, H₀, hC₁, hH₀, hchoice⟩ := log_individual_choice_bounds K hK
  obtain ⟨Ctail, hCtail, hmassTail⟩ := log_compact_scaledModelWeight_conductor_tail_mass
    hdivisor hcond w w.continuous hc
  obtain ⟨Cmass, hCmass, hmassFull⟩ := compact_scaledModelWeight_mass_bound w w.continuous hc
  obtain ⟨Cexp, hCexp, hexp⟩ := height_exponential_tail_arbitrary_power
    (B := 4) (ξ := 1 / 4000) (A := 1) (by norm_num) (by norm_num)
  let C := C₀ * (Real.sqrt Ctail * C₁ + Cmass * Cexp)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨K, C, H₀, hK, hC, hH₀, ?_⟩
  intro H D T hH hD hDH hT v hv hv6 hY hlarge s hs hweight hclass P hP
  dsimp only
  let Y := H / (v : ℝ) ^ 12
  let U := H ^ (2 / 3 + 1 / 1000 : ℝ)
  let V := K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10
  let R := max 2 (V * H ^ (1 / 4000 : ℝ))
  let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
    Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
  let Q := (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)
  let S := (1 + Real.log (Real.log (2 * H))) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) + (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 100000 : ℝ) *
      CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ))
  have hH2 := hH₀.trans hH
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hDpos : 0 < D := by linarith
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hYpos : 0 < Y := by dsimp only [Y]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  obtain ⟨hR, hVB, hb⟩ := hchoice H D hH hD hDH v hv hY hlarge
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hS : S ≤ C₁ * logUpperLoss H := by
    exact (le_add_of_nonneg_right hQ).trans hb
  have hV4 : V ≤ H ^ (4 : ℝ) := by
    have hbase : 2 * H ≤ H ^ 2 := by nlinarith
    calc
      V ≤ (2 * H) ^ (2 : ℝ) := hVB
      _ ≤ (H ^ 2) ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hHpos.le]; norm_num
  have hQsmall : Q ≤ Cexp * H ^ (-1 : ℝ) :=
    hexp H hH1 V R hV hV4 (le_max_right 2 _)
  have hLoss : 0 ≤ logUpperLoss H := zero_le_one.trans (logUpperLoss_ge_one hH2)
  have hpoint (d : ℕ) (hdP : d ∈ P) :
      ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      C * deletionWeightProduct v *
        (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H + Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ)) := by
    let s₀ := s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    let M := ∑ E ∈ s₀, (scaledModelWeight w Y E).re
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ V := by
      have hh := (hlength H U D hHpos hU hDpos v hv k hk d (hP d hdP).1.pos
        (hP d hdP).2.2 E (hs E (hs₀ E hE).1).2 (hweight E (hs₀ E hE).1)).2
      simpa only [U, log_dual_length_identity hHpos] using hh
    have hm : M ≤ Cmass * Y ^ (5 / 6 : ℝ) := hmassFull Y (by linarith) s₀
      (fun E hE => hweight E (hs₀ E hE).1)
    have hmt : M ≤ Ctail * Z := hmassTail Y T (by linarith) hT s₀
      (fun E hE => (hs E (hs₀ E hE).1).2)
      (fun E hE => hweight E (hs₀ E hE).1) (fun E hE => hclass E (hs₀ E hE).1)
    have hmr : Real.sqrt M ≤ Real.sqrt Ctail * Real.sqrt Z := by
      calc
        _ ≤ Real.sqrt (Ctail * Z) := Real.sqrt_le_sqrt hmt
        _ = _ := Real.sqrt_mul hCtail.le _
    have hh := hdual H Y R hH2 hY hR s₀ (fun E hE => hs E (hs₀ E hE).1)
      d v (hP d hdP).1 (hP d hdP).2.1 hv6 (fun E hE => (hs₀ E hE).2)
      U V hU hV hVB hscale
    dsimp only at hh
    have hbound : Real.sqrt M * Y ^ (5 / 12 : ℝ) * S + M * Q ≤
        (Real.sqrt Ctail * C₁ + Cmass * Cexp) *
          (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H +
            Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ)) := by
      have hM0 : 0 ≤ M := Finset.sum_nonneg (fun E _ => hw0 _)
      have hJ : 0 ≤ S := by
        have hj := logUpper_log_ge_one hH2
        have hj' := Real.log_nonneg hj
        dsimp only [S]
        positivity
      calc
        _ ≤ (Real.sqrt Ctail * Real.sqrt Z) * Y ^ (5 / 12 : ℝ) * (C₁ * logUpperLoss H) +
            (Cmass * Y ^ (5 / 6 : ℝ)) * (Cexp * H ^ (-1 : ℝ)) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hmr (by positivity)) hS hJ
            (by positivity)) (mul_le_mul hm hQsmall hQ (by positivity))
        _ ≤ _ := by
          have h₁ : 0 ≤ (Real.sqrt Ctail * C₁) * (Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ)) := by positivity
          have h₂ : 0 ≤ (Cmass * Cexp) * (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H) := by positivity
          apply sub_nonneg.mp
          convert add_nonneg h₁ h₂ using 1 <;> ring
    calc
      _ ≤ C₀ * deletionWeightProduct v * (Real.sqrt M * Y ^ (5 / 12 : ℝ) * S + M * Q) := by
        convert hh using 1 <;> dsimp only [M, S, Q] <;> ring
      _ ≤ C₀ * deletionWeightProduct v * ((Real.sqrt Ctail * C₁ + Cmass * Cexp) *
          (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H +
            Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg hC₀.le (deletionWeightProduct_nonneg v))
      _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ∑ d ∈ P, ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ P, C * deletionWeightProduct v *
        (Real.sqrt Z * Y ^ (5 / 12 : ℝ) * logUpperLoss H +
          Y ^ (5 / 6 : ℝ) * H ^ (-1 : ℝ)) := Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp only [Y, Z]; ring

#print axioms actual_largeConductor_prime_log_choice

end EllipticFirstMoment
