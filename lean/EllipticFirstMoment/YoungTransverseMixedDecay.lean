import EllipticFirstMoment.YoungTransverseAmplitude
import EllipticFirstMoment.YoungTransverseArbitraryDecay

set_option autoImplicit false

/-!
# Arbitrary transverse decay of the actual parameter derivatives

Repeated right-direction differentiation is identified with actual iterated
one-variable derivatives. On each slice, the proved transverse integration-by-parts
bound uses total derivative order n+K. The original
normalized amplitude supplies those bounds through YoungLog.amplitude.

All endpoint derivatives vanish by the fixed support gap. Neither transverse
decay nor endpoint vanishing is assumed. The final data use the actual
frequency t1/3+t2 and total order K+max(1,J). This is the amplitude bridge;
the final two-dimensional near/far kernel combination remains separate.
This development source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungTransverse

open MeasureTheory Set
open scoped ContDiff Interval

/-- Prepend K right-coordinate directions to an existing list of directions. -/
noncomputable def rightDirections {n : ℕ} (v : Fin n → ℝ × ℝ) :
    (k : ℕ) → Fin (n + k) → ℝ × ℝ
  | 0 => v
  | k + 1 => Fin.cons (0, 1) (rightDirections v k)

theorem rightDirections_norm_le {n : ℕ} (v : Fin n → ℝ × ℝ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) :
    ∀ i, ‖rightDirections v k i‖ ≤ 1 := by
  induction k with
  | zero =>
      intro i
      exact hv i
  | succ k ih =>
      intro i
      exact Fin.cases (by simp [rightDirections, Prod.norm_def])
        (fun l => by simpa only [rightDirections, Fin.cons_succ] using ih l) i

theorem derivativeValue_right_contDiff {B : ℝ × ℝ → ℂ}
    (hB : ContDiff ℝ ∞ B) {n : ℕ} (v : Fin n → ℝ × ℝ) (a : ℝ) :
    ContDiff ℝ ∞ (fun b : ℝ => derivativeValue B v (a, b)) :=
  (derivativeValue_contDiff hB v).comp (contDiff_const.prodMk contDiff_id)

/-- The actual k-th derivative of a right-coordinate slice is a directional
evaluation of the total (n+k)-th Fréchet derivative. No mixed-partial
commutation or derivative identity is among the hypotheses. -/
theorem derivativeValue_iteratedDeriv_right {B : ℝ × ℝ → ℂ}
    (hB : ContDiff ℝ ∞ B) {n : ℕ} (v : Fin n → ℝ × ℝ) (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun b : ℝ => derivativeValue B v (a, b)) =
      (fun b : ℝ => derivativeValue B (rightDirections v k) (a, b)) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, rightDirections]
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext b
      simpa only [rightDirections] using
        (derivativeValue_hasDerivAt_right hB (rightDirections v k) a b).deriv

/-- The genuine slice is supported in the original closed vertical box. -/
theorem derivativeValue_right_support_box {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    {n : ℕ} (v : Fin n → ℝ × ℝ) (a : ℝ) :
    Function.support (fun b : ℝ => derivativeValue (YoungLog.amplitude F) v (a, b)) ⊆
      Icc (-Real.log L) (Real.log L) := by
  intro b hb
  by_contra h
  apply hb
  exact derivativeValue_eq_zero_off_box hL hsupport v (fun hbox => h hbox.2)

/-- The finite-order generalization of the existing n<=4 identification.
It is derived again from actual parameter differentiation for every n<=N. -/
theorem amplitudeIntegral_iteratedDeriv_eq_of_finite_bound {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (N : ℕ)
    {B : ℝ} (hbound : ∀ i : ℕ, i ≤ N → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (YoungLog.amplitude F) z‖ ≤ B) :
    ∀ n : ℕ, n ≤ N →
      iteratedDeriv n (amplitudeIntegral F τ) = amplitudeIntegralDerivative F τ n := by
  intro n
  induction n with
  | zero =>
      intro hn
      rw [iteratedDeriv_zero, amplitudeIntegralDerivative_zero]
  | succ n ih =>
      intro hn
      rw [iteratedDeriv_succ, ih (by omega)]
      funext a
      exact (amplitudeIntegralDerivative_hasDerivAt hL hF hsupport τ n
        (hbound (n + 1) hn) a).deriv

/-- K transverse integrations by parts on the actual n-th parameter
integral. The largest derivative order of the transformed amplitude is n+K. -/
theorem amplitudeIntegralDerivative_norm_le_arbitrary {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n K : ℕ)
    {B : ℝ} (hbound : ∀ i : ℕ, i ≤ n + K → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (YoungLog.amplitude F) z‖ ≤ B) (a : ℝ) :
    ‖amplitudeIntegralDerivative F τ n a‖ ≤
      (2 : ℝ) ^ K * B * (2 * verticalRadius L) / (1 + |τ|) ^ K := by
  let v : Fin n → ℝ × ℝ := fun _ => (1, 0)
  let f : ℝ → ℂ := fun b => derivativeValue (YoungLog.amplitude F) v (a, b)
  have hB := YoungLog.amplitude_contDiff hF
  have hv : ∀ i, ‖v i‖ ≤ 1 := by intro i; simp [v, Prod.norm_def]
  have hf : ContDiff ℝ K f :=
    (derivativeValue_right_contDiff hB v a).of_le (by simp)
  have hs : Function.support f ⊆ Icc (-Real.log L) (Real.log L) :=
    derivativeValue_right_support_box hL hsupport v a
  have hder : ∀ k : ℕ, k ≤ K → ∀ b : ℝ, ‖iteratedDeriv k f b‖ ≤ B := by
    intro k hk b
    change ‖iteratedDeriv k (fun y : ℝ =>
      derivativeValue (YoungLog.amplitude F) v (a, y)) b‖ ≤ B
    rw [derivativeValue_iteratedDeriv_right hB v a k]
    exact (derivativeValue_norm_le (rightDirections v k)
      (rightDirections_norm_le v hv k) (a, b)).trans
      (hbound (n + k) (by omega) (a, b))
  have hlog : -Real.log L ≤ Real.log L := by linarith [Real.log_pos hL]
  have hdecay := norm_integral_le_of_compact_interval (τ := τ)
    hlog K f hf hs hder
  change ‖∫ b : ℝ, oscillator τ b * f b‖ ≤ _
  convert hdecay using 1 <;> dsimp only [verticalRadius] <;> ring

/-- Bounds through K+m of the original normalized amplitude give arbitrary
K-th transverse decay for every actual longitudinal derivative through m. -/
theorem amplitudeIntegral_mixed_derivatives_bounded (L : ℝ) (hL : 1 < L)
    (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ K + m → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ τ : ℝ, ∀ n : ℕ, n ≤ m →
        Integrable (iteratedDeriv n (amplitudeIntegral F τ)) ∧
        ∀ a : ℝ, ‖iteratedDeriv n (amplitudeIntegral F τ) a‖ ≤
          C * M / (1 + |τ|) ^ K := by
  obtain ⟨C₀, hC₀, hAmp⟩ := YoungLog.amplitude_derivatives_bounded L hL (K + m)
  let C : ℝ := (2 : ℝ) ^ K * (2 * verticalRadius L) * C₀
  have hC : 0 < C := by
    have hrad := verticalRadius_pos hL
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro F hF hsupport M hM hbound τ n hn
  have hboundB := hAmp F hF hsupport M hM hbound
  rw [amplitudeIntegral_iteratedDeriv_eq_of_finite_bound hL hF hsupport τ
    (K + m) hboundB n (by omega)]
  refine ⟨amplitudeIntegralDerivative_integrable hL hF hsupport τ n, ?_⟩
  intro a
  have hnK : ∀ i : ℕ, i ≤ n + K → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (YoungLog.amplitude F) z‖ ≤ C₀ * M :=
    fun i hi z => hboundB i (by omega) z
  have hdecay := amplitudeIntegralDerivative_norm_le_arbitrary hL hF hsupport τ n K hnK a
  convert hdecay using 1 <;> dsimp only [C] <;> ring

/-- Every actual iterated derivative vanishes at both enlarged horizontal
endpoints. The support gap supplies this for all orders without a bound. -/
theorem amplitudeIntegral_iteratedDeriv_endpoints {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ) :
    iteratedDeriv n (amplitudeIntegral F τ) (-horizontalRadius L) = 0 ∧
      iteratedDeriv n (amplitudeIntegral F τ) (horizontalRadius L) = 0 := by
  have hs : tsupport (amplitudeIntegral F τ) ⊆
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    rw [← amplitudeIntegralDerivative_zero]
    exact amplitudeIntegralDerivative_tsupport_subset hL hsupport τ 0
  have hleft : -horizontalRadius L ∉ tsupport (amplitudeIntegral F τ) := by
    intro hx
    have h := (hs hx).1
    dsimp only [horizontalRadius] at h
    linarith
  have hright : horizontalRadius L ∉ tsupport (amplitudeIntegral F τ) := by
    intro hx
    have h := (hs hx).2
    dsimp only [horizontalRadius] at h
    linarith
  exact ⟨iteratedDeriv_eq_zero_off_tsupport n (amplitudeIntegral F τ) hleft,
    iteratedDeriv_eq_zero_off_tsupport n (amplitudeIntegral F τ) hright⟩

/-- Actual amplitude data at tau=t1/3+t2. Total order K+max(1,J) supplies
the first derivative for the square-root estimate and all J derivatives for
longitudinal integration by parts, with K-th transverse decay in both cases. -/
theorem amplitudeIntegral_arbitrary_oscillation_data (L : ℝ) (hL : 1 < L)
    (J K : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ K + max 1 J → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ t₁ t₂ : ℝ,
        ContDiff ℝ ∞ (amplitudeIntegral F (t₁ / 3 + t₂)) ∧
        HasCompactSupport (amplitudeIntegral F (t₁ / 3 + t₂)) ∧
        (∀ n : ℕ,
          iteratedDeriv n (amplitudeIntegral F (t₁ / 3 + t₂)) (-horizontalRadius L) = 0 ∧
          iteratedDeriv n (amplitudeIntegral F (t₁ / 3 + t₂)) (horizontalRadius L) = 0) ∧
        ∀ n : ℕ, n ≤ max 1 J →
          Integrable (iteratedDeriv n (amplitudeIntegral F (t₁ / 3 + t₂))) ∧
          ∀ a : ℝ, ‖iteratedDeriv n (amplitudeIntegral F (t₁ / 3 + t₂)) a‖ ≤
            C * M / (1 + |t₁ / 3 + t₂|) ^ K := by
  obtain ⟨C, hC, hbound⟩ := amplitudeIntegral_mixed_derivatives_bounded L hL K (max 1 J)
  refine ⟨C, hC, ?_⟩
  intro F hF hsupport M hM hderiv t₁ t₂
  refine ⟨amplitudeIntegral_contDiff hL hF hsupport (t₁ / 3 + t₂),
    amplitudeIntegral_hasCompactSupport hL hsupport (t₁ / 3 + t₂), ?_, ?_⟩
  · exact fun n => amplitudeIntegral_iteratedDeriv_endpoints hL hsupport (t₁ / 3 + t₂) n
  · exact hbound F hF hsupport M hM hderiv (t₁ / 3 + t₂)

#print axioms rightDirections
#print axioms rightDirections_norm_le
#print axioms derivativeValue_right_contDiff
#print axioms derivativeValue_iteratedDeriv_right
#print axioms derivativeValue_right_support_box
#print axioms amplitudeIntegral_iteratedDeriv_eq_of_finite_bound
#print axioms amplitudeIntegralDerivative_norm_le_arbitrary
#print axioms amplitudeIntegral_mixed_derivatives_bounded
#print axioms amplitudeIntegral_iteratedDeriv_endpoints
#print axioms amplitudeIntegral_arbitrary_oscillation_data

end EllipticFirstMoment.YoungTransverse
