import EllipticFirstMoment.LogActualIndividualDual
import EllipticFirstMoment.ActualTwistedDeletedMassBound

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Exponentially short actual duals, including scaled heights below two.
The coefficient estimate and the compact support geometry are proved in
the project. No asymptotic negligibility assertion is assumed. Awaiting
coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem compact_scaledModelWeight_mass_le_global_height
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 0 < Y → Y ≤ H →
      ∀ s : Finset ShortModel, (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤ C * H ^ (5 / 6 : ℝ) := by
  obtain ⟨C₀, hC₀, hlarge⟩ := compact_scaledModelWeight_mass_bound w hw hc
  obtain ⟨C₁, hC₁, hsmall⟩ := compact_scaledModelWeight_bounded_mass w hw hc
  refine ⟨C₀ + C₁, by positivity, ?_⟩
  intro H Y hH hY hYH s hs
  have hHp : 0 ≤ H ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
  by_cases hY1 : 1 ≤ Y
  · calc
      _ ≤ C₀ * Y ^ (5 / 6 : ℝ) := hlarge Y hY1 s hs
      _ ≤ C₀ * H ^ (5 / 6 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hY.le hYH (by norm_num)) hC₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hHp
  · have hh := hsmall Y hY (by linarith) s hs
    have hpow := Real.one_le_rpow hH (by norm_num : (0 : ℝ) ≤ 5 / 6)
    calc
      _ ≤ C₁ := hh
      _ ≤ C₁ * H ^ (5 / 6 : ℝ) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hHp

/-- A nonempty nonsingular scaled support forces a polynomial bound on
its scaling integer, also when the scaled height is less than one. -/
theorem compact_scaledModelWeight_scale_le_height
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℝ, 0 < H → ∀ v : ℕ, 0 < v →
      ∀ E : ShortModel, E.discriminant ≠ 0 →
      scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0 → (v : ℝ) ≤ K * H := by
  obtain ⟨K₀, W, hK₀, hW, hcontrol⟩ := compact_scaledModelWeight_control hw hc
  refine ⟨max 1 K₀, le_max_left _ _, ?_⟩
  intro H hH v hv E hΔ hweight
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hheight := (hcontrol (H / (v : ℝ) ^ 12) (by positivity)).2.2 E hweight
  have hE1 : (1 : ℝ) ≤ E.height := by
    have hint : (1 : ℤ) ≤ E.height := by
      have := E.height_pos_of_discriminant_ne_zero hΔ
      omega
    exact_mod_cast hint
  have hdiv : 1 ≤ K₀ * H / (v : ℝ) ^ 12 := by
    simpa only [mul_div_assoc] using hE1.trans hheight
  have hv12 : (v : ℝ) ^ 12 ≤ K₀ * H := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hvpos 12)).mp hdiv
  have hvl : (v : ℝ) ≤ (v : ℝ) ^ 12 := by
    have h11 : (1 : ℝ) ≤ (v : ℝ) ^ 11 := one_le_pow₀ hv1
    have hh := mul_le_mul_of_nonneg_left h11 hvpos.le
    simpa only [mul_one, ← pow_succ'] using hh
  exact hvl.trans (hv12.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le))

theorem actual_veryShort_twisted_deleted_family
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport w) {ξ A : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 0 < Y → Y ≤ H →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U : ℝ, 0 < U →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2) * H ^ ξ ≤ 1) →
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v * H ^ (5 / 6 - A : ℝ) := by
  obtain ⟨C₀, hC₀, hshort⟩ := actual_exponential_small_length_height hHasse (A := A) hξ
  obtain ⟨C₁, hC₁, hmass⟩ := compact_scaledModelWeight_mass_le_global_height w hw hc
  refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, ?_⟩
  intro H Y hH hY hYH s hs hweight d v hd hd24 hv6 hgood U hU hsmall
  have hHpos : 0 < H := by linarith
  have hkmean (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖actualSmoothedPolynomial E
        (fun n => (jacobiSym (n : ℤ) d : ℂ))
        ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖) ≤
      (C₁ * C₀) * H ^ (5 / 6 - A : ℝ) := by
    have hpoint (E : ShortModel) (hE : E ∈ s) :
        ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
          ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ ≤ C₀ * H ^ (-A) := by
      have hV : 0 < actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 :=
        mul_pos (actualDeletedCovarianceScale_pos hFE E (hs E hE).2
          (Nat.pos_of_mem_divisors hk) hU) (sq_pos_of_pos (Nat.cast_pos.mpr hd.pos))
      rw [actualSmoothedPolynomial_eq_twist_exponential_scale,
        actualSmoothedPolynomial_eq_exponentialScale E _ hV]
      exact hshort H hH _ hV (hsmall k hk E hE) E (hs E hE).1 (hs E hE).2
        _ (fun n => norm_jacobi_intCast_le_one _ _)
    calc
      _ ≤ ∑ E ∈ s, (scaledModelWeight w Y E).re * (C₀ * H ^ (-A)) :=
        Finset.sum_le_sum (fun E hE => mul_le_mul_of_nonneg_left (hpoint E hE) (hw0 _))
      _ = (∑ E ∈ s, (scaledModelWeight w Y E).re) * (C₀ * H ^ (-A)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (C₁ * H ^ (5 / 6 : ℝ)) * (C₀ * H ^ (-A)) :=
        mul_le_mul_of_nonneg_right (hmass H Y hH hY hYH s hweight) (by positivity)
      _ = _ := by rw [show (5 / 6 - A : ℝ) = 5 / 6 + -A by ring, Real.rpow_add hHpos]; ring
  have hb := actual_twisted_deleted_family_le_common_mean hHasse hFE hTw s hs
    (fun E => (scaledModelWeight w Y E).re) (fun E _ => hw0 _)
    hd hd24 hgood hv6 U ((C₁ * C₀) * H ^ (5 / 6 - A : ℝ)) hkmean
  convert hb using 1 <;> ring

#print axioms compact_scaledModelWeight_mass_le_global_height
#print axioms compact_scaledModelWeight_scale_le_height
#print axioms actual_veryShort_twisted_deleted_family

end EllipticFirstMoment
