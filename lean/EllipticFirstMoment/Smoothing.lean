import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential smoothing kernel

This file proves the pointwise estimate `eq:envelope` in the frozen paper.
The proofs quantify over every positive smoothing length, including lengths
that will later depend on the curve. No statement about L-values is assumed.
-/

namespace EllipticFirstMoment

open Set MeasureTheory

/-- The kernel in `eq:kernel`, for the paper's central-point normalization. -/
noncomputable def exponentialKernel (T y : ℝ) : ℝ :=
  (2 * Real.pi / T) * Real.exp (-(2 * Real.pi * y / T))

/-- The paper's common envelope for lengths bounded by `V`. -/
noncomputable def exponentialEnvelope (V y : ℝ) : ℝ :=
  (2 / (Real.exp 1 * y)) * Real.exp (-(Real.pi * y / V))

theorem exponentialKernel_eq (T y : ℝ) :
    exponentialKernel T y =
      (2 * Real.pi / T) * Real.exp (-(2 * Real.pi / T) * y) := by
  unfold exponentialKernel
  congr 1
  congr 1
  ring

theorem exponentialKernel_pos {T : ℝ} (hT : 0 < T) (y : ℝ) :
    0 < exponentialKernel T y := by
  unfold exponentialKernel
  positivity

theorem exponentialKernel_nonneg {T : ℝ} (hT : 0 < T) (y : ℝ) :
    0 ≤ exponentialKernel T y :=
  (exponentialKernel_pos hT y).le

/-- The common envelope for every `0 < T ≤ V`, in a form with `exp (-1)`. -/
theorem exponentialKernel_le_envelope {T V y : ℝ}
    (hT : 0 < T) (hTV : T ≤ V) (hy : 0 < y) :
    exponentialKernel T y ≤
      (2 / y) * Real.exp (-1) * Real.exp (-(Real.pi * y / V)) := by
  have hpeak :
      (2 * Real.pi / T) * Real.exp (-(Real.pi * y / T)) ≤
        (2 / y) * Real.exp (-1) := by
    calc
      (2 * Real.pi / T) * Real.exp (-(Real.pi * y / T)) =
          (2 / y) * ((Real.pi * y / T) * Real.exp (-(Real.pi * y / T))) := by
            field_simp
      _ ≤ (2 / y) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left
          (Real.mul_exp_neg_le_exp_neg_one (Real.pi * y / T)) (by positivity)
  have hdecay : Real.exp (-(Real.pi * y / T)) ≤
      Real.exp (-(Real.pi * y / V)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hT hTV)
  calc
    exponentialKernel T y =
        ((2 * Real.pi / T) * Real.exp (-(Real.pi * y / T))) *
          Real.exp (-(Real.pi * y / T)) := by
      unfold exponentialKernel
      rw [show -(2 * Real.pi * y / T) =
        -(Real.pi * y / T) + -(Real.pi * y / T) by ring, Real.exp_add]
      ring
    _ ≤ ((2 / y) * Real.exp (-1)) * Real.exp (-(Real.pi * y / T)) :=
      mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le
    _ ≤ ((2 / y) * Real.exp (-1)) * Real.exp (-(Real.pi * y / V)) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)

/-- Exactly the paper's envelope `2 / (e * y) * exp (-π * y / V)`. -/
theorem exponentialKernel_le_paperEnvelope {T V y : ℝ}
    (hT : 0 < T) (hTV : T ≤ V) (hy : 0 < y) :
    exponentialKernel T y ≤
      (2 / (Real.exp 1 * y)) * Real.exp (-(Real.pi * y / V)) := by
  convert exponentialKernel_le_envelope hT hTV hy using 1
  simp only [Real.exp_neg]
  field_simp

/-- Integrability on every upper half-line, needed before integral Cauchy. -/
theorem exponentialKernel_integrableOn {T : ℝ} (hT : 0 < T) (c : ℝ) :
    IntegrableOn (exponentialKernel T) (Ioi c) := by
  rw [show exponentialKernel T =
    (fun y => (2 * Real.pi / T) * Real.exp (-(2 * Real.pi / T) * y)) from
    funext (exponentialKernel_eq T)]
  exact (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi / T))
    (neg_neg_of_pos (by positivity)) c).const_mul (2 * Real.pi / T)

/-- Exact mass of the smoothing kernel on an upper half-line. -/
theorem exponentialKernel_integral {T : ℝ} (hT : 0 < T) (c : ℝ) :
    (∫ y : ℝ in Ioi c, exponentialKernel T y) =
      Real.exp (-(2 * Real.pi * c / T)) := by
  have ha : 2 * Real.pi / T ≠ 0 := ne_of_gt (by positivity)
  simp_rw [exponentialKernel_eq]
  rw [integral_const_mul,
    integral_exp_mul_Ioi (a := -(2 * Real.pi / T)) (neg_neg_of_pos (by positivity))]
  simp only [neg_div_neg_eq]
  rw [mul_div_cancel₀ _ ha]
  congr 1
  ring

/-- The mass hypothesis used in `eq:variable-tail-integral`. -/
theorem exponentialKernel_mass_le_one {T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) :
    (∫ y : ℝ in Ioi c, exponentialKernel T y) ≤ 1 := by
  rw [exponentialKernel_integral hT]
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (by positivity)

/-- Cauchy's inequality for a nonnegative weight of total mass at most one.
The integrability hypotheses are explicit, so no interchange or finiteness
assertion about a Dirichlet series is built into this general analytic lemma. -/
theorem weightedIntegral_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D w : α → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hwi : Integrable w μ)
    (hmass : (∫ y, w y ∂μ) ≤ 1)
    (hD : Integrable (fun y => D y * w y) μ)
    (hDsq : Integrable (fun y => D y ^ 2 * w y) μ) :
    (∫ y, D y * w y ∂μ) ^ 2 ≤ ∫ y, D y ^ 2 * w y ∂μ := by
  let m : ℝ := ∫ y, D y * w y ∂μ
  have hnonneg : 0 ≤ ∫ y, (D y - m) ^ 2 * w y ∂μ :=
    integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (hw y))
  have hexpand : (∫ y, (D y - m) ^ 2 * w y ∂μ) =
      (∫ y, D y ^ 2 * w y ∂μ) - (2 * m) * m +
        m ^ 2 * (∫ y, w y ∂μ) := by
    calc
      (∫ y, (D y - m) ^ 2 * w y ∂μ) =
          ∫ y, (D y ^ 2 * w y - (2 * m) * (D y * w y)) + m ^ 2 * w y ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by ring)
      _ = _ := by
        have hadd := integral_add (hDsq.sub (hD.const_mul (2 * m)))
          (hwi.const_mul (m ^ 2))
        simp only [Pi.sub_apply] at hadd
        rw [hadd, integral_sub hDsq (hD.const_mul (2 * m)),
          integral_const_mul, integral_const_mul]
  rw [hexpand] at hnonneg
  have hmass' := mul_le_mul_of_nonneg_left hmass (sq_nonneg m)
  change m ^ 2 ≤ _
  nlinarith

/-- The individual-curve Cauchy step preceding `eq:variable-tail-integral`.
Here `D` may be any real partial-sum function satisfying the stated
integrability hypotheses. Identifying its integral with a smoothed L-series
is a separate theorem. -/
theorem exponentialKernel_integral_sq_le {T : ℝ} (hT : 0 < T)
    {D : ℝ → ℝ}
    (hD : IntegrableOn (fun y => D y * exponentialKernel T y) (Ioi 1))
    (hDsq : IntegrableOn (fun y => D y ^ 2 * exponentialKernel T y) (Ioi 1)) :
    (∫ y : ℝ in Ioi 1, D y * exponentialKernel T y) ^ 2 ≤
      ∫ y : ℝ in Ioi 1, D y ^ 2 * exponentialKernel T y := by
  exact weightedIntegral_sq_le (exponentialKernel_nonneg hT)
    (exponentialKernel_integrableOn hT 1)
    (exponentialKernel_mass_le_one hT (by norm_num)) hD hDsq

/-- The square of one smoothed integral is bounded by the common envelope.
This is valid for every length bounded by `V`, without any regularity
assumption on how the length was selected. -/
theorem exponentialKernel_integral_sq_le_envelope {T V : ℝ}
    (hT : 0 < T) (hTV : T ≤ V) {D : ℝ → ℝ}
    (hD : IntegrableOn (fun y => D y * exponentialKernel T y) (Ioi 1))
    (hDsq : IntegrableOn (fun y => D y ^ 2 * exponentialKernel T y) (Ioi 1))
    (hEnv : IntegrableOn (fun y => D y ^ 2 * exponentialEnvelope V y) (Ioi 1)) :
    (∫ y : ℝ in Ioi 1, D y * exponentialKernel T y) ^ 2 ≤
      ∫ y : ℝ in Ioi 1, D y ^ 2 * exponentialEnvelope V y := by
  refine (exponentialKernel_integral_sq_le hT hD hDsq).trans ?_
  refine integral_mono_ae hDsq hEnv ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun y hy =>
    mul_le_mul_of_nonneg_left
      (exponentialKernel_le_paperEnvelope hT hTV (lt_trans zero_lt_one hy))
      (sq_nonneg (D y)))

/-- The finite-family analytic inequality underlying
`eq:variable-tail-integral`. The lengths and partial-sum functions may vary
with the index. Positivity of the model weights and all required
integrability hypotheses remain explicit. -/
theorem varyingLength_sum_sq_le_envelope {ι : Type*} (s : Finset ι)
    {T W : ι → ℝ} {D : ι → ℝ → ℝ} {V : ℝ}
    (hT : ∀ i ∈ s, 0 < T i) (hTV : ∀ i ∈ s, T i ≤ V)
    (hW : ∀ i ∈ s, 0 ≤ W i)
    (hD : ∀ i ∈ s,
      IntegrableOn (fun y => D i y * exponentialKernel (T i) y) (Ioi 1))
    (hDsq : ∀ i ∈ s,
      IntegrableOn (fun y => D i y ^ 2 * exponentialKernel (T i) y) (Ioi 1))
    (hEnv : ∀ i ∈ s,
      IntegrableOn (fun y => D i y ^ 2 * exponentialEnvelope V y) (Ioi 1)) :
    (∑ i ∈ s, W i * (∫ y : ℝ in Ioi 1, D i y * exponentialKernel (T i) y) ^ 2) ≤
      ∫ y : ℝ in Ioi 1, exponentialEnvelope V y * (∑ i ∈ s, W i * D i y ^ 2) := by
  calc
    (∑ i ∈ s, W i * (∫ y : ℝ in Ioi 1, D i y * exponentialKernel (T i) y) ^ 2) ≤
        ∑ i ∈ s, W i * (∫ y : ℝ in Ioi 1, D i y ^ 2 * exponentialEnvelope V y) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (exponentialKernel_integral_sq_le_envelope (hT i hi) (hTV i hi)
          (hD i hi) (hDsq i hi) (hEnv i hi)) (hW i hi)
    _ = ∫ y : ℝ in Ioi 1, ∑ i ∈ s, W i * (D i y ^ 2 * exponentialEnvelope V y) := by
      rw [integral_finsetSum s (fun i hi => (hEnv i hi).const_mul (W i))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring)

#print axioms exponentialKernel_eq
#print axioms exponentialKernel_pos
#print axioms exponentialKernel_nonneg
#print axioms exponentialKernel_le_envelope
#print axioms exponentialKernel_le_paperEnvelope
#print axioms exponentialKernel_integrableOn
#print axioms exponentialKernel_integral
#print axioms exponentialKernel_mass_le_one
#print axioms weightedIntegral_sq_le
#print axioms exponentialKernel_integral_sq_le
#print axioms exponentialKernel_integral_sq_le_envelope
#print axioms varyingLength_sum_sq_le_envelope

end EllipticFirstMoment
