import EllipticFirstMoment.LogActualSmallConductorDual
import EllipticFirstMoment.ActualSmallConductorSupport

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! The exact logarithmic small-class estimate on the actual scaled support.
The conductor scale and the nonzero first coordinate are proved from
the fixed compact positive-quadrant weight. Compilation is still required. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_smallConductor_support_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {κ : ℝ} (hκ : 0 < κ) (A₀ B₀ : ℝ) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧ ∀ H U D : ℝ,
      2 ≤ H → 0 < U → 2 ≤ D → K * H / U ≤ (2 * H) ^ B₀ →
      2 * D ≤ (2 * H) ^ A₀ → ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p % 24 = 1 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ T : ℝ, 1 ≤ T → (∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) →
      let Y := H / (v : ℝ) ^ 12
      let L := ((K * H / U) / (v : ℝ) ^ 10) * (2 * D) ^ 2
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) *
        ∑ d ∈ F.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v *
          ((1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
              (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) *
            (Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2 +
              Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)) +
            (F.card : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) *
              Y ^ (5 / 6 : ℝ)) := by
  obtain ⟨K₀, hK₀, hsupport⟩ := actualDeletedCovarianceScale_on_support
    hcond w w.continuous hc
  obtain ⟨C, hC, hdual⟩ := actual_smallConductor_twisted_deleted_prime_logarithmic
    poisson hMS hHasse hMertens hG hdivisor hFE hTw hcond w hw hw0 hc hκ A₀ B₀
  let K : ℝ := K₀ + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hK₀K : K₀ ≤ K := by dsimp only [K]; linarith
  refine ⟨K, C, hK1, hC, ?_⟩
  intro H U D hH hU hD hKB hDA N hN F hF v hv hv6 hY s hs hweight T hT hclass
  dsimp only
  have hHpos : 0 < H := by linarith
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv10 : 1 ≤ (v : ℝ) ^ 10 := one_le_pow₀ hv1
  let Y : ℝ := H / (v : ℝ) ^ 12
  have hYpos : 0 < Y := by dsimp only [Y]; positivity
  let Vmax : ℝ := (K * H / U) / (v : ℝ) ^ 10
  have hV : 0 < Vmax := by dsimp only [Vmax]; positivity
  have hVB : Vmax ≤ (2 * H) ^ B₀ :=
    (div_le_self (by positivity : 0 ≤ K * H / U) hv10).trans hKB
  have hneg (E : ShortModel) (hE : E ∈ s) : E.discriminant < 0 :=
    scaledModelWeight_discriminant_neg w hwa hYpos E (hweight E hE)
  have ha0 (E : ShortModel) (hE : E ∈ s) : E.a ≠ 0 := by
    have ha := hwa ((E.a : ℝ) / Y ^ (1 / 3 : ℝ), (E.b : ℝ) / Y ^ (1 / 2 : ℝ))
      (hweight E hE)
    intro hz
    simp only [hz, Int.cast_zero, zero_div, lt_self_iff_false] at ha
  have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
      (E : ShortModel) (hE : E ∈ s) : actualDeletedCovarianceScale E k U ≤ Vmax := by
    have h := (hsupport H U hHpos hU v hv k hk E (ne_of_lt (hneg E hE)) (hweight E hE)).2
    apply h.trans
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀K hHpos.le) hU.le)
      (pow_nonneg hvR.le 10)
  exact hdual H Y D hH hY hD hDA N hN F hF s
    (fun E hE => ⟨hs E hE, hneg E hE⟩) ha0 hweight v hv hv6 U Vmax T
    hU hV hVB hT hclass hscale

#print axioms actual_smallConductor_support_prime_logarithmic

end EllipticFirstMoment
