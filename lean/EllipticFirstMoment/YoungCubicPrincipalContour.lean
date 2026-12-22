import EllipticFirstMoment.PrincipalDirichletGrowth
import EllipticFirstMoment.YoungCubicNonprincipalContour
import EllipticFirstMoment.YoungCubicCompactBound
import EllipticFirstMoment.PrincipalMellinPoleRemoval
import EllipticFirstMoment.VerticalStripSimplePole

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! # The principal first Mellin contour and its actual residue

The proved principal Dirichlet L-function bound grows linearly on a
fixed positive-real-part strip when `1 ≤ |Im s|`. Together with the
fourth-power kernel bound it gives cubic decay for the original Mellin
integrand. Continuity on each vertical line avoiding the pole handles
the remaining compact interval. Thus both vertical integrability and
the vanishing of both horizontal edges follow from proved estimates.

The residue and the entire regular part are those of the actual
Dirichlet polynomial times the actual cubic Mellin kernel. A preliminary
theorem isolates the kernel bound in `YoungCubicMellinKernelInput`.
The final theorem supplies the proved construction of that input and
has no kernel-bound, integrability, or horizontal-limit premise.
Constants in this file may depend on the modulus and on the fixed
second Mellin variable, so no uniform averaged arithmetic estimate
is asserted.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter
open scoped ContDiff Topology

theorem cubic_decay_le_transverseWeight {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    C / (1 + |t|) ^ 3 ≤ C * RawMellin.transverseWeight t := by
  calc
    _ ≤ C / (1 + |t|) ^ 2 := by
      apply div_le_div_of_nonneg_left hC (by positivity)
      exact pow_le_pow_right₀ (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
        (by decide : (2 : ℕ) ≤ 3)
    _ = _ := by rw [transverseWeight_eq_inv_sq, div_eq_mul_inv]

/-- Continuity fills the compact gap in a tail estimate. No assertion
of continuity across the complex pole is needed. -/
theorem integrable_of_continuous_cubic_tail {φ : ℝ → ℂ}
    (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 1 ≤ |t| → ‖φ t‖ ≤ C / (1 + |t|) ^ 3) :
    Integrable φ := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
      hφ.continuousOn
  have hM₀ : 0 ≤ M :=
    (norm_nonneg (φ 0)).trans (hM 0 (by constructor <;> norm_num))
  have hbound (t : ℝ) :
      ‖φ t‖ ≤ (C + 4 * M) * RawMellin.transverseWeight t := by
    by_cases ht : |t| ≤ 1
    · have htm : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht
      have hden : (1 + |t|) ^ 2 ≤ (4 : ℝ) := by
        have hbase : 1 + |t| ≤ (2 : ℝ) := by linarith
        calc
          _ ≤ (2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|) hbase 2
          _ = 4 := by norm_num
      rw [transverseWeight_eq_inv_sq, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        ‖φ t‖ * (1 + |t|) ^ 2 ≤ M * (1 + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_right (hM t htm) (sq_nonneg _)
        _ ≤ M * 4 := mul_le_mul_of_nonneg_left hden hM₀
        _ ≤ C + 4 * M := by linarith
    · calc
        ‖φ t‖ ≤ C / (1 + |t|) ^ 3 := htail t (le_of_not_ge ht)
        _ ≤ C * RawMellin.transverseWeight t := cubic_decay_le_transverseWeight hC t
        _ ≤ (C + 4 * M) * RawMellin.transverseWeight t :=
          mul_le_mul_of_nonneg_right (by linarith)
            (RawMellin.transverseWeight_nonneg t)
  apply (RawMellin.transverseWeight_integrable_and_bound.1.const_mul (C + 4 * M)).mono'
  · exact hφ.aestronglyMeasurable
  · exact Eventually.of_forall hbound

theorem horizontal_integral_norm_le_of_cubic_tail {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3)
    {t : ℝ} (ht : 1 ≤ |t|) :
    ‖∫ σ : ℝ in a..b, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * RawMellin.transverseWeight t * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro σ hσ
  rw [uIoc_of_le hab] at hσ
  exact (hbound σ ⟨hσ.1.le, hσ.2⟩ t ht).trans
    (cubic_decay_le_transverseWeight hC t)

theorem horizontal_integral_tendsto_zero_of_cubic_tail {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3) :
    Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun T : ℝ => C * RawMellin.transverseWeight T * |b - a|) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (transverseWeight_tendsto_zero.const_mul C).mul_const |b - a|
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact horizontal_integral_norm_le_of_cubic_tail hab hC hbound
    (hT.trans (le_abs_self T))

theorem horizontal_integral_neg_tendsto_zero_of_cubic_tail {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3) :
    Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun T : ℝ => C * RawMellin.transverseWeight T * |b - a|) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (transverseWeight_tendsto_zero.const_mul C).mul_const |b - a|
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have ht : 1 ≤ |(-T : ℝ)| := by
    simpa only [abs_neg] using hT.trans (le_abs_self T)
  simpa only [RawMellin.transverseWeight, abs_neg] using
    horizontal_integral_norm_le_of_cubic_tail hab hC hbound ht

/-- A tail bound for the genuine principal L-function and the genuine
kernel. The constant is uniform in the first real part on the strip. -/
theorem youngCubic_principal_exists_cubic_tail_bound
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {ℓ : ℕ} [NeZero ℓ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (σ₂ u : ℝ) (d : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖(1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (d * youngCubicMellinKernel F U V q
          ((σ : ℂ) + (t : ℂ) * Complex.I)
          ((σ₂ : ℂ) + (u : ℂ) * Complex.I))‖ ≤ C / (1 + |t|) ^ 3 := by
  obtain ⟨B, hB, hkernel⟩ := youngCubicMellinKernel_exists_strip_quartic_bound
    hYoung hL F hF hsupport hU hV q hq a b σ₂ u
  have hbpos : 0 < b := ha.trans_le hab
  let G : ℝ := (2 : ℝ) ^ ℓ.primeFactors.card * (1 + 1 / a) * (b + 1)
  have hG : 0 < G := by dsimp [G]; positivity
  let C : ℝ := G * (‖d‖ + 1) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro σ hσ t ht
  have hLbound :
      ‖(1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        G * (1 + |t|) := by
    simpa [G] using principal_LFunction_norm_le_positive_strip ℓ (a := a) (b := b) ha
      (s := (σ : ℂ) + (t : ℂ) * Complex.I)
      (by simpa using hσ.1) (by simpa using hσ.2) (by simpa using ht)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (G * (1 + |t|)) * ((‖d‖ + 1) * (B / (1 + |t|) ^ 4)) := by
      apply mul_le_mul hLbound ?_ (by positivity) (by positivity)
      exact mul_le_mul (by linarith : ‖d‖ ≤ ‖d‖ + 1) (hkernel σ hσ t)
        (norm_nonneg _) (by positivity)
    _ = C / (1 + |t|) ^ 3 := by
      dsimp [C]
      have ht₀ : 1 + |t| ≠ 0 := by positivity
      field_simp [ht₀]
      <;> ring

/-- The restriction to a vertical line is continuous precisely where
the principal pole is avoided; global continuity is not assumed. -/
theorem youngCubic_principal_vertical_continuous
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {ℓ : ℕ} [NeZero ℓ] (s₂ d : ℂ) {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun t : ℝ =>
      (1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (d * youngCubicMellinKernel F U V q
          ((σ : ℂ) + (t : ℂ) * Complex.I) s₂)) := by
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hLcont : Continuous (fun t : ℝ =>
      (1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hsne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro hs
      apply hσ
      simpa using congrArg Complex.re hs
    exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      (x := t) (DirichletCharacter.differentiableAt_LFunction
        (1 : DirichletCharacter ℂ ℓ) _ (Or.inl hsne)).continuousAt hline.continuousAt
  have hkernel : Continuous (fun s₁ : ℂ => youngCubicMellinKernel F U V q s₁ s₂) :=
    (youngCubicMellinKernel_differentiable_first hL hU hV hF hsupport q hq s₂).continuous
  exact hLcont.mul ((hkernel.comp hline).const_mul d)

/-- The two vertical integrals and both horizontal limits are proved
inside the theorem. The right-minus-left normalization is `2π` times
the actual residue, because both vertical integrals use `dt`. -/
theorem youngCubic_principal_contour_shift
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ)
    {α β : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (σ₂ u : ℝ) :
    (∫ t : ℝ, (1 : DirichletCharacter ℂ ℓ).LFunction
      ((β : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q ((β : ℂ) + (t : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) -
      (∫ t : ℝ, (1 : DirichletCharacter ℂ ℓ).LFunction
        ((α : ℂ) + (t : ℂ) * Complex.I) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q ((α : ℂ) + (t : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * ((principalDirichletResidue ℓ : ℂ) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  let s₂ : ℂ := (σ₂ : ℂ) + (u : ℂ) * Complex.I
  let d : ℂ := dirichletPolynomial χ coeff ns s₂
  let f : ℂ → ℂ := fun s₁ =>
    (1 : DirichletCharacter ℂ ℓ).LFunction s₁ * (d * youngCubicMellinKernel F U V q s₁ s₂)
  let g : ℂ → ℂ :=
    youngCubicDirichletRegularPart F U V q (1 : DirichletCharacter ℂ ℓ) χ coeff ns s₂
  let r : ℂ := (principalDirichletResidue ℓ : ℂ) *
    (d * youngCubicMellinKernel F U V q 1 s₂)
  have hab : α ≤ β := (hα₁.trans hβ).le
  obtain ⟨C, hC, hbound⟩ := youngCubic_principal_exists_cubic_tail_bound
    hYoung hL F hF hsupport hU hV q hq (ℓ := ℓ) hα hab σ₂ u d
  have htail : ∀ σ ∈ Icc α β, ∀ t : ℝ, 1 ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3 := by
    simpa only [f, s₂] using hbound
  have hcont (σ : ℝ) (hσ : σ ≠ 1) :
      Continuous (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    exact youngCubic_principal_vertical_continuous (zero_lt_one.trans hL) hU hV
      hF.continuous hsupport q hq (ℓ := ℓ) s₂ d hσ
  have hinta := integrable_of_continuous_cubic_tail (hcont α hα₁.ne) hC.le
    (htail α ⟨le_rfl, hab⟩)
  have hintb := integrable_of_continuous_cubic_tail (hcont β hβ.ne') hC.le
    (htail β ⟨hab, le_rfl⟩)
  have hht := horizontal_integral_tendsto_zero_of_cubic_tail hab hC.le htail
  have hhb := horizontal_integral_neg_tendsto_zero_of_cubic_tail hab hC.le htail
  have hg : Differentiable ℂ g :=
    youngCubicDirichletRegularPart_differentiable (zero_lt_one.trans hL) hU hV
      hF.continuous hsupport q hq (1 : DirichletCharacter ℂ ℓ) χ coeff ns s₂
  have heq : ∀ s : ℂ, s ≠ 1 → f s = g s + r / (s - 1) := by
    intro s hs
    simpa only [f, g, r, d, if_pos rfl, ite_true] using
      youngCubicDirichlet_integrand_eq_regularPart_add_pole F U V q
        (1 : DirichletCharacter ℂ ℓ) χ coeff ns s₂ hs
  exact vertical_integral_difference_eq_residue_of_simple_pole hg heq hα₁ hβ
    hinta hintb hht hhb

/-- The actual principal contour shift with the compact-kernel estimate
supplied by its independent integral proof. All remaining hypotheses
describe the amplitude, scales, characters, and contour endpoints. -/
theorem youngCubic_principal_contour_shift_proved
    {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ)
    {α β : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (σ₂ u : ℝ) :
    (∫ t : ℝ, (1 : DirichletCharacter ℂ ℓ).LFunction
      ((β : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q ((β : ℂ) + (t : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) -
      (∫ t : ℝ, (1 : DirichletCharacter ℂ ℓ).LFunction
        ((α : ℂ) + (t : ℂ) * Complex.I) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q ((α : ℂ) + (t : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
        2 * (Real.pi : ℂ) * ((principalDirichletResidue ℓ : ℂ) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  exact youngCubic_principal_contour_shift youngCubicMellinKernelInput_proved
    hL F hF hsupport hU hV q hq (ℓ := ℓ) χ coeff ns hα hα₁ hβ σ₂ u

#print axioms cubic_decay_le_transverseWeight
#print axioms integrable_of_continuous_cubic_tail
#print axioms horizontal_integral_norm_le_of_cubic_tail
#print axioms horizontal_integral_tendsto_zero_of_cubic_tail
#print axioms horizontal_integral_neg_tendsto_zero_of_cubic_tail
#print axioms youngCubic_principal_exists_cubic_tail_bound
#print axioms youngCubic_principal_vertical_continuous
#print axioms youngCubic_principal_contour_shift
#print axioms youngCubic_principal_contour_shift_proved

end EllipticFirstMoment
