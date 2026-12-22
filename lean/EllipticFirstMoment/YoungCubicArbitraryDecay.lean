import EllipticFirstMoment.YoungCubicCompactBound
import EllipticFirstMoment.YoungTransverseMixedDecay
import EllipticFirstMoment.YoungLongitudinalIterated

set_option autoImplicit false

/-!
# Arbitrary decay of the actual cubic Mellin kernel

The actual transverse amplitude supplies K-fold decay together with every
longitudinal derivative needed through max(1,J). The uniform square-root
estimate and J genuine longitudinal integrations by parts then give both
bounds for the exact two-dimensional kernel. The original amplitude is
controlled only through total order K+max(1,J).

The first theorem retains the signed phase alpha=2*pi*U^3/(V*q). The second
uses the manuscript ratio U^3/(V*|q|). Its far threshold depends only on L,
not on J, K, the amplitude, or either Mellin frequency. Both signs of q and
every positive U,V are retained. No kernel bound is an input.

Development source: awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Interval ContDiff

/-- The exact signed-phase version. The first bound holds at all frequencies;
the second holds in the same far region for every prescribed order J.
The constants are chosen before the amplitude, scales and frequencies. -/
theorem youngCubicMellinKernel_arbitrary_decay_signed
    (L : ℝ) (hL : 1 < L) (J K : ℕ) :
    ∃ C_s C_f : ℝ, 0 < C_s ∧ 0 < C_f ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ K + max 1 J → ∀ z : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        (‖youngCubicMellinKernel F U V q
            ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
            ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          C_s * M * Real.sqrt U * Real.sqrt V /
            Real.sqrt (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) /
              (1 + |t₁ / 3 + t₂|) ^ K) ∧
        (6 * Real.exp (3 * YoungTransverse.horizontalRadius L) *
            (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) < |t₁| →
          ‖youngCubicMellinKernel F U V q
              ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
              ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
            C_f * M * Real.sqrt U * Real.sqrt V / |t₁| ^ J /
              (1 + |t₁ / 3 + t₂|) ^ K) := by
  let A := YoungTransverse.horizontalRadius L
  have hA : 0 < A := YoungTransverse.horizontalRadius_pos hL
  obtain ⟨C_T, hC_T, hTransverse⟩ :=
    YoungTransverse.amplitudeIntegral_arbitrary_oscillation_data L hL J K
  obtain ⟨C_S, hC_S, hSqrt⟩ := YoungLogOscillation.exists_uniform_sqrt_bound A hA
  obtain ⟨C_J, hC_J, hFar⟩ :=
    YoungLongitudinal.exists_arbitrary_longitudinal_far_bound J
  refine ⟨C_S * C_T, C_J * C_T * (2 * A), by positivity, by positivity, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q _hq t₁ t₂
  let τ := t₁ / 3 + t₂
  let α := 2 * Real.pi * U ^ 3 / (V * (q : ℝ))
  let f := YoungTransverse.amplitudeIntegral F τ
  let B := C_T * M / (1 + |τ|) ^ K
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hf, _hcompact, hends, hb⟩ :=
    hTransverse F hF hsupport M hM hderiv t₁ t₂
  have hnorm :
      ‖youngCubicMellinKernel F U V q
          ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ =
        (Real.sqrt U * Real.sqrt V) *
          ‖∫ x in -A..A, youngLogExponential α t₁ x * f x‖ := by
    rw [youngCubicMellinKernel_eq_transverse_interval hL hF.continuous hsupport hU hV,
      norm_mul, young_central_log_scale_norm]
  constructor
  · have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
    have hf₀ : ∀ x ∈ Icc (-A) A, ‖f x‖ ≤ B := by
      intro x _hx
      simpa only [iteratedDeriv_zero] using (hb 0 (by omega)).2 x
    have hf₁ : ∀ x ∈ Icc (-A) A, ‖deriv f x‖ ≤ B := by
      intro x _hx
      simpa only [iteratedDeriv_one] using (hb 1 (le_max_left 1 J)).2 x
    have hI := hSqrt α t₁ B hB f hf₂ hf₀ hf₁
    rw [hnorm]
    calc
      _ ≤ (Real.sqrt U * Real.sqrt V) *
          (C_S * B / Real.sqrt (1 + |α|)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by dsimp only [B, α, τ]; ring
  · intro hfar
    have hI := hFar (-A) A (by linarith) α t₁ hfar f hf B hB
      (fun k hk x _hx => (hb k (hk.trans (le_max_right 1 J))).2 x)
      (fun k _hk => (hends k).1) (fun k _hk => (hends k).2)
    have hlength : |A - (-A)| = 2 * A := by
      rw [abs_of_nonneg (by linarith : 0 ≤ A - (-A))]
      ring
    rw [hlength] at hI
    rw [hnorm]
    calc
      _ ≤ (Real.sqrt U * Real.sqrt V) * (C_J * B * (2 * A) / |t₁| ^ J) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by dsimp only [B, τ]; ring

/-- The manuscript ratio R=U^3/(V*|q|) gives square-root decay at every
frequency and arbitrary longitudinal far decay, with K-fold transverse
decay in both cases. The displayed far-threshold coefficient depends only
on L. Choosing J=0 gives the all-frequency assertion using K+1 derivatives. -/
theorem youngCubicMellinKernel_arbitrary_decay
    (L : ℝ) (hL : 1 < L) (J K : ℕ) :
    ∃ C_s C_f : ℝ, 0 < C_s ∧ 0 < C_f ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ K + max 1 J → ∀ z : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        (‖youngCubicMellinKernel F U V q
            ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
            ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          C_s * M * Real.sqrt U * Real.sqrt V /
            Real.sqrt (1 + U ^ 3 / (V * |(q : ℝ)|)) /
              (1 + |t₁ / 3 + t₂|) ^ K) ∧
        (6 * Real.exp (3 * YoungTransverse.horizontalRadius L) * (1 + 2 * Real.pi) *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) < |t₁| →
          ‖youngCubicMellinKernel F U V q
              ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
              ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
            C_f * M * Real.sqrt U * Real.sqrt V / |t₁| ^ J /
              (1 + |t₁ / 3 + t₂|) ^ K) := by
  obtain ⟨C_s, C_f, hC_s, hC_f, hbound⟩ :=
    youngCubicMellinKernel_arbitrary_decay_signed L hL J K
  refine ⟨C_s, C_f, hC_s, hC_f, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q hq t₁ t₂
  obtain ⟨hsqrt, hfarBound⟩ := hbound F hF hsupport M hM hderiv U V hU hV q hq t₁ t₂
  let R := U ^ 3 / (V * |(q : ℝ)|)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hphase : |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| = 2 * Real.pi * R :=
    young_cubic_phase_abs hU hV q
  constructor
  · have hphase_lower : 1 + R ≤ 1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| := by
      rw [hphase]
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hmul := mul_le_mul_of_nonneg_right hpi hR
      linarith
    have hroot : Real.sqrt (1 + R) ≤
        Real.sqrt (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) :=
      Real.sqrt_le_sqrt hphase_lower
    apply hsqrt.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity : 0 < 1 + R)) hroot
  · intro hfar
    apply hfarBound
    have hphase_upper : 1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| ≤
        (1 + 2 * Real.pi) * (1 + R) := by
      rw [hphase]
      nlinarith [Real.pi_pos]
    apply lt_of_le_of_lt _ hfar
    calc
      6 * Real.exp (3 * YoungTransverse.horizontalRadius L) *
          (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ≤
        6 * Real.exp (3 * YoungTransverse.horizontalRadius L) *
          ((1 + 2 * Real.pi) * (1 + R)) :=
        mul_le_mul_of_nonneg_left hphase_upper (by positivity)
      _ = _ := by dsimp only [R]; ring

#print axioms youngCubicMellinKernel_arbitrary_decay_signed
#print axioms youngCubicMellinKernel_arbitrary_decay

end EllipticFirstMoment
