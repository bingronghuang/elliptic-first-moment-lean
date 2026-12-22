import EllipticFirstMoment.YoungNonstationary
import EllipticFirstMoment.YoungVanDerCorput
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# The complete one-dimensional logarithmic cubic oscillation bound

The actual phase is α exp(3x)+tx on [-A,A]. The near estimate applies the
proved complex-amplitude van der Corput theorem. The far estimate applies
the proved twofold nonstationary integration by parts. The final constant
is selected before α,t,η,M and the amplitude; η ranges over (0,1].

This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungLogOscillation

open MeasureTheory Set
open scoped Interval

theorem phase_contDiff (α t : ℝ) : ContDiff ℝ 2 (youngLogPhase α t) := by
  unfold youngLogPhase
  fun_prop

theorem phase_deriv (α t : ℝ) : deriv (youngLogPhase α t) = youngLogSlope α t := by
  funext x
  exact (youngLogPhase_hasDerivAt α t x).deriv

theorem phase_deriv_two (α t x : ℝ) :
    deriv (deriv (youngLogPhase α t)) x = 9 * α * Real.exp (3 * x) := by
  rw [phase_deriv]
  exact (youngLogSlope_hasDerivAt α t x).deriv

private theorem integral_norm_le {A M : ℝ} (hA : 0 ≤ A)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (-A) A))
    (hM : ∀ x ∈ Icc (-A) A, ‖f x‖ ≤ M) :
    (∫ x in -A..A, ‖f x‖) ≤ 2 * A * M := by
  have hab : -A ≤ A := by linarith
  calc
    _ ≤ ∫ _x in -A..A, M := intervalIntegral.integral_mono_on hab
      (ContinuousOn.intervalIntegrable_of_Icc hab hf.norm)
      (continuous_const.intervalIntegrable _ _) hM
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

theorem trivial_norm_le {A M : ℝ} (hA : 0 ≤ A) (α t : ℝ) (f : ℝ → ℂ)
    (hM : ∀ x ∈ Icc (-A) A, ‖f x‖ ≤ M) :
    ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤ 2 * A * M := by
  have hab : -A ≤ A := by linarith
  calc
    _ ≤ M * |A - -A| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hx' : x ∈ Icc (-A) A := by
        have hx'' : x ∈ uIcc (-A) A := ⟨hx.1.le, hx.2⟩
        simpa only [uIcc_of_le hab] using hx''
      rw [norm_mul, youngLogExponential_norm, one_mul]
      exact hM x hx'
    _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ A - -A)]; ring

/-- A uniform square-root estimate, valid for every t and for α=0 as well. -/
theorem exists_uniform_sqrt_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α t M : ℝ), 0 ≤ M → ∀ f : ℝ → ℂ,
      ContDiff ℝ 2 f →
      (∀ x ∈ Icc (-A) A, ‖f x‖ ≤ M) →
      (∀ x ∈ Icc (-A) A, ‖deriv f x‖ ≤ M) →
      ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤
        C * M / Real.sqrt (1 + |α|) := by
  let c := 9 * Real.exp (-3 * A)
  let C := 2 * A * Real.sqrt 2 +
    8 * (1 + 2 * A) * Real.sqrt 2 / Real.sqrt c + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsmall : 2 * A * Real.sqrt 2 ≤ C := by
    have hterm : 0 ≤ 8 * (1 + 2 * A) * Real.sqrt 2 / Real.sqrt c := by positivity
    dsimp [C]
    linarith
  have hClarge : 8 * (1 + 2 * A) * Real.sqrt 2 / Real.sqrt c ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ 2 * A * Real.sqrt 2 := by positivity
    linarith
  refine ⟨C, hC, ?_⟩
  intro α t M hM f hf hf₀ hf₁
  have hab : -A ≤ A := by linarith
  have hs : 0 < Real.sqrt (1 + |α|) := Real.sqrt_pos.mpr (by positivity)
  by_cases hα : |α| ≤ 1
  · have hsle : Real.sqrt (1 + |α|) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by linarith)
    have hcoeff : 2 * A * Real.sqrt (1 + |α|) ≤ C :=
      (mul_le_mul_of_nonneg_left hsle (by positivity)).trans hCsmall
    apply (trivial_norm_le hA.le α t f hf₀).trans
    apply (le_div_iff₀ hs).mpr
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hM]
  · have hαpos : 0 < |α| := lt_trans (by norm_num) (lt_of_not_ge hα)
    have hlam : 0 < c * |α| := mul_pos hc hαpos
    have hphase : ∀ x ∈ Icc (-A) A,
        c * |α| ≤ |deriv (deriv (youngLogPhase α t)) x| := by
      intro x hx
      rw [phase_deriv_two]
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
        abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-3 * A) ≤ Real.exp (3 * x) :=
        Real.exp_le_exp.mpr (by linarith [hx.1])
      dsimp only [c]
      nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg α)]
    have hfC₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have hv := YoungVanDerCorput.second_derivative_amplitude_norm_le_of_contDiff
      hab hlam (youngLogPhase α t) (phase_contDiff α t) hphase f hfC₁ hf₀
    change ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤
      (8 / Real.sqrt (c * |α|)) * (M + ∫ x in -A..A, ‖deriv f x‖) at hv
    have hI := integral_norm_le hA.le (deriv f)
      (hf.continuous_deriv (by norm_num)).continuousOn hf₁
    have hbase : ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤
        (8 * (1 + 2 * A) / Real.sqrt (c * |α|)) * M := by
      apply hv.trans
      calc
        _ ≤ (8 / Real.sqrt (c * |α|)) * (M + 2 * A * M) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hI) (by positivity)
        _ = _ := by ring
    have hsα : 0 < Real.sqrt |α| := Real.sqrt_pos.mpr hαpos
    have hsprod : Real.sqrt (c * |α|) = Real.sqrt c * Real.sqrt |α| :=
      Real.sqrt_mul hc.le _
    have hsle : Real.sqrt (1 + |α|) ≤ Real.sqrt 2 * Real.sqrt |α| := by
      calc
        _ ≤ Real.sqrt (2 * |α|) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := Real.sqrt_mul (by norm_num) _
    have hcoeff : 8 * (1 + 2 * A) / Real.sqrt (c * |α|) ≤
        C / Real.sqrt (1 + |α|) := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hlam) hs).mpr
      have hCl := (div_le_iff₀ hsc).mp hClarge
      calc
        _ ≤ 8 * (1 + 2 * A) * (Real.sqrt 2 * Real.sqrt |α|) :=
          mul_le_mul_of_nonneg_left hsle (by positivity)
        _ = (8 * (1 + 2 * A) * Real.sqrt 2) * Real.sqrt |α| := by ring
        _ ≤ (C * Real.sqrt c) * Real.sqrt |α| :=
          mul_le_mul_of_nonneg_right hCl hsα.le
        _ = _ := by rw [hsprod]; ring
    calc
      _ ≤ (8 * (1 + 2 * A) / Real.sqrt (c * |α|)) * M := hbase
      _ ≤ (C / Real.sqrt (1 + |α|)) * M := mul_le_mul_of_nonneg_right hcoeff hM
      _ = _ := by ring

/-- The far estimate with the actual first two amplitude derivatives bounded by M. -/
theorem far_norm_le {A α t M : ℝ} (hA : 0 < A)
    (hfar : 6 * Real.exp (3 * A) * (1 + |α|) < |t|)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x ∈ Icc (-A) A, ‖f x‖ ≤ M)
    (hf₁ : ∀ x ∈ Icc (-A) A, ‖deriv f x‖ ≤ M)
    (hf₂ : ∀ x ∈ Icc (-A) A, ‖deriv (deriv f) x‖ ≤ M)
    (ha : f (-A) = 0) (hb : f A = 0)
    (ha₁ : deriv f (-A) = 0) (hb₁ : deriv f A = 0) :
    ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤ 368 * A * M / |t| ^ 2 := by
  have hab : -A ≤ A := by linarith
  have hbase := youngLogExponential_far_norm_le_of_contDiff hab hfar f hf ha hb ha₁ hb₁
  have hfC₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hg : Continuous (fun x =>
      4 * ‖deriv (deriv f) x‖ + 36 * ‖deriv f x‖ + 144 * ‖f x‖) :=
    ((continuous_const.mul hfC₁.continuous_deriv_one.norm).add
      (continuous_const.mul (hf.continuous_deriv (by norm_num)).norm)).add
      (continuous_const.mul hf.continuous.norm)
  have hI : (∫ x in -A..A,
      4 * ‖deriv (deriv f) x‖ + 36 * ‖deriv f x‖ + 144 * ‖f x‖) ≤
      368 * A * M := by
    calc
      _ ≤ ∫ _x in -A..A, 184 * M :=
        intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun x hx => by linarith [hf₀ x hx, hf₁ x hx, hf₂ x hx])
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  exact hbase.trans (div_le_div_of_nonneg_right hI (sq_nonneg _))

/-- The elementary near-region comparison, uniformly for 0<η≤1. -/
theorem near_profile {u v k η : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hk : 1 ≤ k)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hvk : v ≤ k * u) :
    1 / Real.sqrt u ≤ k ^ 2 * u ^ (1 / 2 + η) * v ^ (-1 - η) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hk0 : 0 ≤ k := (by norm_num : (0 : ℝ) ≤ 1).trans hk
  have hp : v ^ (1 + η) ≤ k ^ 2 * u ^ (1 + η) := by
    calc
      _ ≤ (k * u) ^ (1 + η) :=
        Real.rpow_le_rpow hv0.le hvk (by linarith)
      _ = k ^ (1 + η) * u ^ (1 + η) := Real.mul_rpow hk0 hu0.le
      _ ≤ k ^ 2 * u ^ (1 + η) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_two] using
            (Real.rpow_le_rpow_of_exponent_le hk (show 1 + η ≤ (2 : ℝ) by linarith)))
          (Real.rpow_nonneg hu0.le _)
  have heq : u ^ (1 + η) / Real.sqrt u = u ^ (1 / 2 + η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hu0]
    congr 1
    ring
  have hneg : v ^ (-1 - η) = 1 / v ^ (1 + η) := by
    rw [show -1 - η = -(1 + η) by ring, Real.rpow_neg hv0.le] <;>
      simp only [one_div]
  have hquot : 1 / Real.sqrt u ≤ (k ^ 2 * u ^ (1 / 2 + η)) / v ^ (1 + η) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hv0 _)).mpr
    calc
      _ = v ^ (1 + η) / Real.sqrt u := by ring
      _ ≤ (k ^ 2 * u ^ (1 + η)) / Real.sqrt u :=
        div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _)
      _ = k ^ 2 * (u ^ (1 + η) / Real.sqrt u) := by ring
      _ = _ := by rw [heq]
  exact hquot.trans_eq (by rw [hneg]; ring)

/-- The elementary far-region comparison, uniformly for 0<η≤1. -/
theorem far_profile {u T η : ℝ} (hu : 1 ≤ u) (hT : 1 ≤ T)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    1 / T ^ 2 ≤ 4 * (u ^ (1 / 2 + η) * (1 + T) ^ (-1 - η)) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hv0 : 0 < 1 + T := by linarith
  have hfirst : 1 / T ^ 2 ≤ 4 / (1 + T) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hT0) (sq_pos_of_pos hv0)).mpr
    nlinarith [sq_nonneg (T - 1)]
  have hneg : (1 + T) ^ (-2 : ℝ) = 1 / (1 + T) ^ (2 : ℕ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hv0.le, Real.rpow_two] <;>
      simp only [one_div]
  have hp : 1 ≤ u ^ (1 / 2 + η) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hu (show (0 : ℝ) ≤ 1 / 2 + η by linarith))
  have hsecond : 1 / (1 + T) ^ (2 : ℕ) ≤
      u ^ (1 / 2 + η) * (1 + T) ^ (-1 - η) := by
    rw [← hneg]
    calc
      _ ≤ (1 + T) ^ (-1 - η) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + T) (by linarith)
      _ = 1 * (1 + T) ^ (-1 - η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hv0.le _)
  calc
    _ ≤ 4 / (1 + T) ^ 2 := hfirst
    _ = 4 * (1 / (1 + T) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsecond (by norm_num)

/-- The complete actual one-dimensional estimate. The constant is fixed before
all frequencies, signs, exponents and amplitudes. -/
theorem exists_log_oscillation_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α t η M : ℝ), 0 < η → η ≤ 1 → 0 ≤ M →
      ∀ f : ℝ → ℂ, ContDiff ℝ 2 f →
      (∀ x ∈ Icc (-A) A, ‖f x‖ ≤ M) →
      (∀ x ∈ Icc (-A) A, ‖deriv f x‖ ≤ M) →
      (∀ x ∈ Icc (-A) A, ‖deriv (deriv f) x‖ ≤ M) →
      f (-A) = 0 → f A = 0 → deriv f (-A) = 0 → deriv f A = 0 →
      ‖∫ x in -A..A, youngLogExponential α t x * f x‖ ≤
        C * M * (1 + |α|) ^ (1 / 2 + η) * (1 + |t|) ^ (-1 - η) := by
  obtain ⟨C₀, hC₀, hroot⟩ := exists_uniform_sqrt_bound A hA
  let K := 6 * Real.exp (3 * A)
  let C := C₀ * (K + 1) ^ 2 + 1472 * A + 1
  have hE : 1 < Real.exp (3 * A) := Real.one_lt_exp_iff.mpr (by linarith)
  have hK : 1 < K := by dsimp [K]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hCn : C₀ * (K + 1) ^ 2 ≤ C := by dsimp [C]; linarith
  have hCf : 1472 * A ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ C₀ * (K + 1) ^ 2 := by positivity
    linarith
  refine ⟨C, hC, ?_⟩
  intro α t η M hη hη₁ hM f hf hf₀ hf₁ hf₂ ha hb ha₁ hb₁
  let P := (1 + |α|) ^ (1 / 2 + η) * (1 + |t|) ^ (-1 - η)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  by_cases hnear : |t| ≤ K * (1 + |α|)
  · have hprofile := near_profile
      (by linarith [abs_nonneg α] : (1 : ℝ) ≤ 1 + |α|)
      (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)
      (by linarith : 1 ≤ K + 1) hη hη₁
      (show 1 + |t| ≤ (K + 1) * (1 + |α|) by nlinarith [abs_nonneg α])
    have hcoeff : 1 / Real.sqrt (1 + |α|) ≤ (K + 1) ^ 2 * P := by
      simpa only [P, mul_assoc] using hprofile
    calc
      _ ≤ C₀ * M / Real.sqrt (1 + |α|) := hroot α t M hM f hf hf₀ hf₁
      _ = (C₀ * M) * (1 / Real.sqrt (1 + |α|)) := by ring
      _ ≤ (C₀ * M) * ((K + 1) ^ 2 * P) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = (C₀ * (K + 1) ^ 2) * M * P := by ring
      _ ≤ C * M * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn hM) hP
      _ = _ := by dsimp [P]; ring
  · have hfar : 6 * Real.exp (3 * A) * (1 + |α|) < |t| := lt_of_not_ge hnear
    have hT : 1 ≤ |t| := by
      have hprod : K ≤ K * (1 + |α|) := by
        calc
          K = K * 1 := by ring
          _ ≤ K * (1 + |α|) := mul_le_mul_of_nonneg_left
            (by linarith [abs_nonneg α]) (by linarith)
      have hgt : K * (1 + |α|) < |t| := lt_of_not_ge hnear
      linarith
    have hprofile : 1 / |t| ^ 2 ≤ 4 * P := by
      simpa only [P] using far_profile
        (by linarith [abs_nonneg α] : (1 : ℝ) ≤ 1 + |α|) hT hη hη₁
    calc
      _ ≤ 368 * A * M / |t| ^ 2 := far_norm_le hA hfar f hf hf₀ hf₁ hf₂ ha hb ha₁ hb₁
      _ = (368 * A * M) * (1 / |t| ^ 2) := by ring
      _ ≤ (368 * A * M) * (4 * P) :=
        mul_le_mul_of_nonneg_left hprofile (by positivity)
      _ = (1472 * A) * M * P := by ring
      _ ≤ C * M * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf hM) hP
      _ = _ := by dsimp [P]; ring

#print axioms phase_contDiff
#print axioms phase_deriv
#print axioms phase_deriv_two
#print axioms trivial_norm_le
#print axioms exists_uniform_sqrt_bound
#print axioms far_norm_le
#print axioms near_profile
#print axioms far_profile
#print axioms exists_log_oscillation_bound

end EllipticFirstMoment.YoungLogOscillation

