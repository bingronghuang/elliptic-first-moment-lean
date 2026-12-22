import EllipticFirstMoment.ActualSmallConductorDual

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The actual small-conductor dual on the scaled compact support

The actual conductor bound on support and k dividing rad(v)^2 give
Vmax=(K*H/U)/v^10. Positive first-coordinate support supplies the
negative discriminant. Neither fact is supplied as a hypothesis about
the L-function family. The scale constant is at least one and is fixed
before H,U,v and all model and twist sets. The exponential truncation
error remains explicit. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariance_scaled_height_mass {H : ℝ} (hH : 0 ≤ H)
    {v : ℕ} (hv : 0 < v) (κ : ℝ) :
    (v : ℝ) ^ κ * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
      H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 + κ) := by
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hy := ActualDeletedDualBound.scaled_div_rpow hH hvR 12 (5 / 6 : ℝ)
  simp only [Nat.cast_ofNat,
    show -((12 : ℝ) * (5 / 6 : ℝ)) = (-10 : ℝ) by norm_num] at hy
  rw [hy]
  calc
    _ = H ^ (5 / 6 : ℝ) * ((v : ℝ) ^ (-10 : ℝ) * (v : ℝ) ^ κ) := by ring
    _ = _ := by rw [← Real.rpow_add hvR]

/-- The fixed-v small-squareclass branch with the actual geometric
scale inserted and every deletion index already summed. The remaining
premises specify the finite family and the paper's parameter ranges. -/
theorem actual_smallConductor_support_log_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧ ∀ H U : ℝ, 2 ≤ H → 0 < U →
      K * H / U ≤ (2 * H) ^ B →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → (Q : ℝ) ≤ (2 * H) ^ A →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, d.Prime ∧ d % 24 = 1) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ T : ℝ, 0 ≤ T → (∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) →
      let Y := H / (v : ℝ) ^ 12
      let L := ((K * H / U) / (v : ℝ) ^ 10) * (Q : ℝ) ^ 2
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v U‖ ≤
        C * H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 + κ) *
          (Real.log (2 * H) * (Y * Q * N) ^ κ *
            Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
            Real.sqrt T +
            (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨K₀, hK₀, hsupport⟩ := actualDeletedCovarianceScale_on_support
    hcond w w.continuous hc
  obtain ⟨C, hC, hdual⟩ := actual_smallConductor_twisted_deleted_log_bound
    poisson hMS hHasse hFE hTw hcond w hw hw0 hc hκ A B
  let K : ℝ := K₀ + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hK₀K : K₀ ≤ K := by dsimp only [K]; linarith
  refine ⟨K, C, hK1, hC, ?_⟩
  intro H U hH hU hKB Q N hQ hN hQA D hDQ hD v hv hv6 hY s hs hweight T hT hclass
  dsimp only
  have hHpos : 0 < H := by linarith
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv10 : 1 ≤ (v : ℝ) ^ 10 := one_le_pow₀ hv1
  let Vmax : ℝ := (K * H / U) / (v : ℝ) ^ 10
  have hV : 0 < Vmax := by dsimp only [Vmax]; positivity
  have hVB : Vmax ≤ (2 * H) ^ B := by
    exact (div_le_self (by positivity : 0 ≤ K * H / U) hv10).trans hKB
  have hneg (E : ShortModel) (hE : E ∈ s) : E.discriminant < 0 :=
    scaledModelWeight_discriminant_neg w hwa (by positivity) E (hweight E hE)
  have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
      (E : ShortModel) (hE : E ∈ s) : actualDeletedCovarianceScale E k U ≤ Vmax := by
    have h := (hsupport H U hHpos hU v hv k hk E (ne_of_lt (hneg E hE)) (hweight E hE)).2
    apply h.trans
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀K hHpos.le) hU.le)
      (pow_nonneg hvR.le 10)
  have h := hdual H (H / (v : ℝ) ^ 12) hH hY Q N hQ hN hQA D hDQ hD s
    (fun E hE => ⟨hs E hE, hneg E hE⟩) hweight v hv hv6 U Vmax T hU hV hVB hT hclass hscale
  apply h.trans_eq
  have he := covariance_scaled_height_mass hHpos.le hv κ
  have hc : C * (v : ℝ) ^ κ * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
      C * H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 + κ) := by
    calc
      _ = C * ((v : ℝ) ^ κ * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ)) := by ring
      _ = _ := by rw [he]; ring
  simpa only [hc, Vmax]

#print axioms covariance_scaled_height_mass
#print axioms actual_smallConductor_support_log_bound

end EllipticFirstMoment
