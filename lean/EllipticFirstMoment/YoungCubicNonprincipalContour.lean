import EllipticFirstMoment.NonprincipalDirichletAbel
import EllipticFirstMoment.VerticalStripContour
import EllipticFirstMoment.YoungCubicMellinIntegrability
import EllipticFirstMoment.CompactMellinAnalytic

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual nonprincipal cubic Mellin contour shift

The only unformalized analytic premise is the explicitly named pure
Young kernel input. The character partial-sum bound, L-function growth,
kernel holomorphy, vertical integrability, vanishing horizontal edges
and Cauchy deformation are proved in the project.

For fixed t₂ the kernel has fourth-power decay in t₁. The actual
nonprincipal L-function has linear growth, leaving cubic decay.
All constants here may depend on the fixed modulus and the fixed t₂;
no uniform averaged arithmetic estimate is asserted by this file.

New file, awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

theorem rpow_le_endpoint_sum {U a b σ : ℝ} (hU : 0 < U) (hσ : σ ∈ Icc a b) :
    U ^ σ ≤ U ^ a + U ^ b := by
  by_cases hU₁ : 1 ≤ U
  · exact (Real.rpow_le_rpow_of_exponent_le hU₁ hσ.2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hU.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hU (le_of_not_ge hU₁) hσ.1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hU.le _))

theorem transverseWeight_eq_inv_sq (t : ℝ) :
    RawMellin.transverseWeight t = ((1 + |t|) ^ 2)⁻¹ := by
  rw [RawMellin.transverseWeight, Real.rpow_neg (by positivity), Real.rpow_two]

theorem one_add_abs_le_transverse_scale (t u : ℝ) :
    1 + |t| ≤ (3 * (1 + |u|)) * (1 + |t / 3 + u|) := by
  have ht : |t| ≤ 3 * (|t / 3 + u| + |u|) := by
    have h := abs_sub (t / 3 + u) u
    have he : t / 3 + u - u = t / 3 := by ring
    rw [he, abs_div] at h
    norm_num at h
    linarith
  nlinarith [abs_nonneg u, abs_nonneg (t / 3 + u),
    mul_nonneg (abs_nonneg u) (abs_nonneg (t / 3 + u))]

theorem transverseWeight_affine_le (t u : ℝ) :
    RawMellin.transverseWeight (t / 3 + u) ≤
      (3 * (1 + |u|)) ^ 2 * RawMellin.transverseWeight t := by
  rw [transverseWeight_eq_inv_sq, transverseWeight_eq_inv_sq]
  have hfrac : 1 / (1 + |t / 3 + u|) ^ 2 ≤
      (3 * (1 + |u|)) ^ 2 / (1 + |t|) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, mul_pow] using
      pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|)
        (one_add_abs_le_transverse_scale t u) 2
  simpa only [one_div, div_eq_mul_inv, one_mul] using hfrac

theorem youngCubicMellinKernel_exists_strip_majorant
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (a b σ₂ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ ∈ Icc a b, ∀ t u : ℝ,
      ‖youngCubicMellinKernel F U V q
        ((σ : ℂ) + (t : ℂ) * Complex.I)
        ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        B * RawMellin.transverseWeight t * RawMellin.transverseWeight (t / 3 + u) := by
  obtain ⟨N, C, hC, hbound⟩ := youngCubicMellinKernel_fixed_strip_bound
    hYoung (η := 1) (by norm_num) (by norm_num) hL a b σ₂ σ₂
  obtain ⟨M, hM, hderiv⟩ :=
    (supportedInPositiveBox_hasCompactSupport hsupport).exists_bound_iteratedFDeriv hF N
  let B : ℝ := C * (M + 1) * (U ^ a + U ^ b) * V ^ σ₂ *
    (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + (1 : ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro σ hσ t u
  have h := hbound F hF hsupport (M + 1) (by positivity)
    (fun n hn z => (hderiv n hn z).trans (by linarith)) U V hU hV q hq
    σ hσ σ₂ ⟨le_rfl, le_rfl⟩ t u
  calc
    _ ≤ C * (M + 1) * U ^ σ * V ^ σ₂ *
        (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + (1 : ℝ)) *
          RawMellin.transverseWeight t * RawMellin.transverseWeight (t / 3 + u) := by
      simpa only [RawMellin.transverseWeight, show (-1 - (1 : ℝ)) = -2 by norm_num] using h
    _ ≤ B * RawMellin.transverseWeight t * RawMellin.transverseWeight (t / 3 + u) := by
      dsimp [B]
      have ht := RawMellin.transverseWeight_nonneg t
      have htu := RawMellin.transverseWeight_nonneg (t / 3 + u)
      gcongr
      exact rpow_le_endpoint_sum hU hσ

theorem youngCubicMellinKernel_exists_strip_quartic_bound
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (a b σ₂ u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖youngCubicMellinKernel F U V q
        ((σ : ℂ) + (t : ℂ) * Complex.I)
        ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 4 := by
  obtain ⟨B, hB, hb⟩ := youngCubicMellinKernel_exists_strip_majorant
    hYoung hL F hF hsupport hU hV q hq a b σ₂
  refine ⟨B * (3 * (1 + |u|)) ^ 2, by positivity, ?_⟩
  intro σ hσ t
  calc
    _ ≤ B * RawMellin.transverseWeight t * RawMellin.transverseWeight (t / 3 + u) :=
      hb σ hσ t u
    _ ≤ B * RawMellin.transverseWeight t *
        ((3 * (1 + |u|)) ^ 2 * RawMellin.transverseWeight t) :=
      mul_le_mul_of_nonneg_left (transverseWeight_affine_le t u)
        (mul_nonneg hB.le (RawMellin.transverseWeight_nonneg t))
    _ = (B * (3 * (1 + |u|)) ^ 2) / (1 + |t|) ^ 4 := by
      rw [transverseWeight_eq_inv_sq]
      have ht : 1 + |t| ≠ 0 := by positivity
      field_simp [ht]
      <;> ring

theorem nonprincipal_LFunction_norm_le_on_strip {ℓ : ℕ} [NeZero ℓ]
    (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    {a b σ : ℝ} (ha : 0 < a) (hσ : σ ∈ Icc a b) (t : ℝ) :
    ‖ρ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((ℓ : ℝ) / a) * (1 + b) * (1 + |t|) := by
  have hσpos : 0 < σ := ha.trans_le hσ.1
  have hbpos : 0 < b := hσpos.trans_le hσ.2
  have hn : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ (1 + b) * (1 + |t|) := by
    calc
      _ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = σ + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσpos]
      _ ≤ (1 + b) * (1 + |t|) := by
        nlinarith [hσ.2, abs_nonneg t, mul_nonneg hbpos.le (abs_nonneg t)]
  calc
    _ ≤ ((ℓ : ℝ) / a) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ :=
      nonprincipal_LFunction_norm_le_on_rightHalfPlane ρ hρ ha (by simpa using hσ.1)
    _ ≤ ((ℓ : ℝ) / a) * ((1 + b) * (1 + |t|)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

theorem youngCubic_nonprincipal_exists_cubic_bound
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (σ₂ u : ℝ) (d : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖ρ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (d * youngCubicMellinKernel F U V q
          ((σ : ℂ) + (t : ℂ) * Complex.I)
          ((σ₂ : ℂ) + (u : ℂ) * Complex.I))‖ ≤ C / (1 + |t|) ^ 3 := by
  obtain ⟨B, hB, hb⟩ := youngCubicMellinKernel_exists_strip_quartic_bound
    hYoung hL F hF hsupport hU hV q hq a b σ₂ u
  have hℓ : 0 < (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hbpos : 0 < b := ha.trans_le hab
  let C : ℝ := ((ℓ : ℝ) / a) * (1 + b) * (‖d‖ + 1) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro σ hσ t
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (((ℓ : ℝ) / a) * (1 + b) * (1 + |t|)) *
        ((‖d‖ + 1) * (B / (1 + |t|) ^ 4)) := by
      gcongr
      · exact nonprincipal_LFunction_norm_le_on_strip ρ hρ ha hσ t
      · linarith
      · exact hb σ hσ t
    _ = C / (1 + |t|) ^ 3 := by
      dsimp [C]
      have ht : 1 + |t| ≠ 0 := by positivity
      field_simp [ht]
      <;> ring

theorem youngCubic_nonprincipal_contour_shift
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (σ₂ u : ℝ) (d : ℂ) :
    (∫ t : ℝ, ρ.LFunction ((a : ℂ) + (t : ℂ) * Complex.I) *
      (d * youngCubicMellinKernel F U V q
        ((a : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
    ∫ t : ℝ, ρ.LFunction ((b : ℂ) + (t : ℂ) * Complex.I) *
      (d * youngCubicMellinKernel F U V q
        ((b : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := youngCubic_nonprincipal_exists_cubic_bound
    hYoung hL F hF hsupport hU hV q hq ρ hρ ha hab σ₂ u d
  have hhol : Differentiable ℂ (fun s₁ : ℂ =>
      ρ.LFunction s₁ * (d * youngCubicMellinKernel F U V q s₁
        ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) :=
    (DirichletCharacter.differentiable_LFunction hρ).mul
      ((youngCubicMellinKernel_differentiable_first
        (zero_lt_one.trans hL) hU hV hF.continuous hsupport q hq
          ((σ₂ : ℂ) + (u : ℂ) * Complex.I)).const_mul d)
  apply vertical_integral_eq_of_strip_bound (C := C) hhol hab
  intro σ hσ t
  calc
    _ ≤ C / (1 + |t|) ^ 3 := hb σ hσ t
    _ ≤ C / (1 + |t|) ^ 2 := by
      apply div_le_div_of_nonneg_left hC.le (by positivity)
      exact pow_le_pow_right₀ (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
        (by decide : (2 : ℕ) ≤ 3)
    _ = C * RawMellin.transverseWeight t := by
      rw [transverseWeight_eq_inv_sq, div_eq_mul_inv]

#print axioms rpow_le_endpoint_sum
#print axioms transverseWeight_eq_inv_sq
#print axioms one_add_abs_le_transverse_scale
#print axioms transverseWeight_affine_le
#print axioms youngCubicMellinKernel_exists_strip_majorant
#print axioms youngCubicMellinKernel_exists_strip_quartic_bound
#print axioms nonprincipal_LFunction_norm_le_on_strip
#print axioms youngCubic_nonprincipal_exists_cubic_bound
#print axioms youngCubic_nonprincipal_contour_shift

end EllipticFirstMoment
