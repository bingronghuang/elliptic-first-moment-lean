import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-measure Cauchy step in the vertical integration of
`raw:one-k-generic`. All integrability requirements are explicit.
Draft pending compilation; not included in the certified root. -/

namespace EllipticFirstMoment

open MeasureTheory

theorem integral_sq_le_mass_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ}
    (h₁ : Integrable (fun _ : α => (1 : ℝ)) μ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hM : 0 < ∫ _ : α, (1 : ℝ) ∂μ) :
    (∫ x, f x ∂μ) ^ 2 ≤
      (∫ _ : α, (1 : ℝ) ∂μ) * ∫ x, f x ^ 2 ∂μ := by
  let M : ℝ := ∫ _ : α, (1 : ℝ) ∂μ
  let I : ℝ := ∫ x, f x ∂μ
  let m : ℝ := I / M
  have hm : m * M = I := div_mul_cancel₀ _ hM.ne'
  have hnonneg : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he : (∫ x, (f x - m) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - (2 * m) * I + m ^ 2 * M := by
    calc
      _ = ∫ x, (f x ^ 2 - (2 * m) * f x) + m ^ 2 * 1 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
      _ = _ := by
        have hlinear : Integrable (fun x : α => (2 * m) * f x) μ :=
          hf.const_mul (2 * m)
        have hsub : Integrable (fun x : α => f x ^ 2 - (2 * m) * f x) μ :=
          hf₂.sub hlinear
        have hconstant : Integrable (fun _ : α => m ^ 2 * (1 : ℝ)) μ :=
          h₁.const_mul (m ^ 2)
        rw [integral_add hsub hconstant, integral_sub hf₂ hlinear,
          integral_const_mul, integral_const_mul]
  rw [he] at hnonneg
  have hscaled := mul_nonneg hM.le hnonneg
  have halg : M * ((∫ x, f x ^ 2 ∂μ) - (2 * m) * I + m ^ 2 * M) =
      M * (∫ x, f x ^ 2 ∂μ) - I ^ 2 := by
    rw [← hm]
    ring
  change 0 ≤ M * _ at hscaled
  rw [halg] at hscaled
  change I ^ 2 ≤ M * _
  linarith

theorem integral_Icc_sq_le {u v : ℝ} (huv : u < v) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc u v))
    (hf₂ : IntegrableOn (fun t => f t ^ 2) (Set.Icc u v)) :
    (∫ t : ℝ in Set.Icc u v, f t) ^ 2 ≤
      (v - u) * ∫ t : ℝ in Set.Icc u v, f t ^ 2 := by
  have hmass : (∫ _ : ℝ in Set.Icc u v, (1 : ℝ)) = v - u := by
    simp [integral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal,
      (sub_pos.mpr huv).le]
  have h := integral_sq_le_mass_mul_integral_sq
    (μ := volume.restrict (Set.Icc u v)) (f := f)
    (continuous_const.integrableOn_Icc) hf hf₂ (by rw [hmass]; linarith)
  rwa [hmass] at h

/-- A finite family of continuous functions has the exact Cauchy bound
needed after summing the L-function mean squares. -/
theorem integral_sqrt_sum_sq_le {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i))
    {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in Set.Icc (-T) T, Real.sqrt (∑ i ∈ s, ‖f i t‖ ^ 2)) ^ 2 ≤
      (2 * T) * ∑ i ∈ s, ∫ t : ℝ in Set.Icc (-T) T, ‖f i t‖ ^ 2 := by
  let F : ℝ → ℝ := fun t => ∑ i ∈ s, ‖f i t‖ ^ 2
  have hF : Continuous F :=
    continuous_finsetSum s (fun i hi => (hf i hi).norm.pow 2)
  have hFnonneg (t : ℝ) : 0 ≤ F t :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqrt : Continuous (fun t => Real.sqrt (F t)) := hF.sqrt
  have hsq (t : ℝ) : (Real.sqrt (F t)) ^ 2 = F t := Real.sq_sqrt (hFnonneg t)
  have h := integral_Icc_sq_le (by linarith : -T < T)
    hsqrt.integrableOn_Icc (hsqrt.pow 2).integrableOn_Icc
  simp_rw [hsq] at h
  have hsum : (∫ t : ℝ in Set.Icc (-T) T, F t) =
      ∑ i ∈ s, ∫ t : ℝ in Set.Icc (-T) T, ‖f i t‖ ^ 2 :=
    integral_finsetSum s (fun i hi => ((hf i hi).norm.pow 2).integrableOn_Icc)
  rw [hsum] at h
  convert h using 1 <;> ring

end EllipticFirstMoment
