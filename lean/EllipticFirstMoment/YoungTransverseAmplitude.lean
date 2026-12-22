import EllipticFirstMoment.YoungLogAmplitude
import EllipticFirstMoment.YoungTransverseIBP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

/-!
# The actual transverse integral and its first two parameter derivatives

The transverse amplitude is the integral of exp(i τ b) times the actual
logarithmic amplitude. Parameter differentiation is justified on a fixed
compact b interval by mathlib's differentiation-under-integral theorem.
Two integrations by parts in b use at most four derivatives of the original
amplitude. Fixed directional evaluations avoid any assumption about mixed
partial derivatives. This source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment.YoungTransverse

open MeasureTheory Set
open scoped ContDiff Interval

noncomputable def derivativeValue (B : ℝ × ℝ → ℂ) {n : ℕ}
    (v : Fin n → ℝ × ℝ) (z : ℝ × ℝ) : ℂ :=
  iteratedFDeriv ℝ n B z v

theorem derivativeValue_contDiff {B : ℝ × ℝ → ℂ}
    (hB : ContDiff ℝ ∞ B) {n : ℕ} (v : Fin n → ℝ × ℝ) :
    ContDiff ℝ ∞ (derivativeValue B v) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℂ v).contDiff.comp
    (hB.iteratedFDeriv_right (by simp))

theorem derivativeValue_norm_le {B : ℝ × ℝ → ℂ} {n : ℕ}
    (v : Fin n → ℝ × ℝ) (hv : ∀ i, ‖v i‖ ≤ 1) (z : ℝ × ℝ) :
    ‖derivativeValue B v z‖ ≤ ‖iteratedFDeriv ℝ n B z‖ := by
  exact (iteratedFDeriv ℝ n B z).unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr hv)

theorem derivativeValue_hasDerivAt_left {B : ℝ × ℝ → ℂ}
    (hB : ContDiff ℝ ∞ B) {n : ℕ} (v : Fin n → ℝ × ℝ) (a b : ℝ) :
    HasDerivAt (fun x : ℝ => derivativeValue B v (x, b))
      (derivativeValue B (Fin.cons (1, 0) v) (a, b)) a := by
  have hD := (derivativeValue_contDiff hB v).differentiable (by simp)
  have hd := (hD (a, b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  have hi := hB.differentiable_iteratedFDeriv (m := n)
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
  have he : fderiv ℝ (derivativeValue B v) (a, b) (1, 0) =
      derivativeValue B (Fin.cons (1, 0) v) (a, b) := by
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n B y v) (a, b) (1, 0) =
      iteratedFDeriv ℝ (n + 1) B (a, b) (Fin.cons (1, 0) v)
    simpa only [Fin.cons_zero, Fin.tail_cons] using!
      ((hi (a, b)).iteratedFDeriv_succ_apply_left'
        (m := Fin.cons (1, 0) v)).symm
  simpa only [Function.comp_def, id_eq, he] using! hd

theorem derivativeValue_hasDerivAt_right {B : ℝ × ℝ → ℂ}
    (hB : ContDiff ℝ ∞ B) {n : ℕ} (v : Fin n → ℝ × ℝ) (a b : ℝ) :
    HasDerivAt (fun y : ℝ => derivativeValue B v (a, y))
      (derivativeValue B (Fin.cons (0, 1) v) (a, b)) b := by
  have hD := (derivativeValue_contDiff hB v).differentiable (by simp)
  have hd := (hD (a, b)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have hi := hB.differentiable_iteratedFDeriv (m := n)
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
  have he : fderiv ℝ (derivativeValue B v) (a, b) (0, 1) =
      derivativeValue B (Fin.cons (0, 1) v) (a, b) := by
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n B y v) (a, b) (0, 1) =
      iteratedFDeriv ℝ (n + 1) B (a, b) (Fin.cons (0, 1) v)
    simpa only [Fin.cons_zero, Fin.tail_cons] using!
      ((hi (a, b)).iteratedFDeriv_succ_apply_left'
        (m := Fin.cons (0, 1) v)).symm
  simpa only [Function.comp_def, id_eq, he] using! hd

theorem oscillator_contDiff (τ : ℝ) : ContDiff ℝ ∞ (oscillator τ) := by
  unfold oscillator
  have hm : ContDiff ℝ ∞ (fun x : ℝ => ((τ : ℂ) * Complex.I) * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact hm.cexp

noncomputable def horizontalRadius (L : ℝ) : ℝ := 4 * Real.log L / 3 + 1

noncomputable def verticalRadius (L : ℝ) : ℝ := Real.log L + 1

theorem horizontalRadius_pos {L : ℝ} (hL : 1 < L) : 0 < horizontalRadius L := by
  have := Real.log_pos hL
  unfold horizontalRadius
  linarith

theorem verticalRadius_pos {L : ℝ} (hL : 1 < L) : 0 < verticalRadius L := by
  have := Real.log_pos hL
  unfold verticalRadius
  linarith

noncomputable def amplitudeIntegral (F : ℝ × ℝ → ℂ) (τ a : ℝ) : ℂ :=
  ∫ b : ℝ, oscillator τ b * YoungLog.amplitude F (a, b)

noncomputable def amplitudeIntegralDerivative (F : ℝ × ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (a : ℝ) : ℂ :=
  ∫ b : ℝ, oscillator τ b *
    derivativeValue (YoungLog.amplitude F) (fun _ : Fin n => (1, 0)) (a, b)

theorem amplitudeIntegralDerivative_zero (F : ℝ × ℝ → ℂ) (τ : ℝ) :
    amplitudeIntegralDerivative F τ 0 = amplitudeIntegral F τ := by
  funext a
  simp only [amplitudeIntegralDerivative, amplitudeIntegral, derivativeValue,
    iteratedFDeriv_zero_apply]

theorem derivativeValue_eq_zero_off_box {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    {n : ℕ} (v : Fin n → ℝ × ℝ) {z : ℝ × ℝ}
    (hz : z ∉ YoungLog.supportBox L) :
    derivativeValue (YoungLog.amplitude F) v z = 0 := by
  unfold derivativeValue
  rw [YoungLog.amplitude_derivative_eq_zero_off_box hL hsupport n hz]
  rfl

theorem derivativeValue_right_support {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    {n : ℕ} (v : Fin n → ℝ × ℝ) (a τ : ℝ) :
    Function.support (fun b : ℝ => oscillator τ b *
      derivativeValue (YoungLog.amplitude F) v (a, b)) ⊆
      Ioc (-verticalRadius L) (verticalRadius L) := by
  intro b hb
  have hn : derivativeValue (YoungLog.amplitude F) v (a, b) ≠ 0 := by
    intro h
    exact hb (by simp only [h, mul_zero])
  have hbox : (a, b) ∈ YoungLog.supportBox L := by
    by_contra h
    exact hn (derivativeValue_eq_zero_off_box hL hsupport v h)
  change a ∈ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) ∧
    b ∈ Icc (-Real.log L) (Real.log L) at hbox
  constructor <;> dsimp [verticalRadius] <;> linarith [hbox.2.1, hbox.2.2]

theorem amplitudeIntegralDerivative_eq_setIntegral {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (τ : ℝ) (n : ℕ) (a : ℝ) :
    amplitudeIntegralDerivative F τ n a =
      ∫ b : ℝ in Icc (-verticalRadius L) (verticalRadius L), oscillator τ b *
        derivativeValue (YoungLog.amplitude F) (fun _ : Fin n => (1, 0)) (a, b) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro b hb
  by_contra h
  exact hb (Ioc_subset_Icc_self
    (derivativeValue_right_support hL hsupport (fun _ : Fin n => (1, 0)) a τ h))

theorem amplitudeIntegralDerivative_contDiff {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (amplitudeIntegralDerivative F τ n) := by
  have hB := YoungLog.amplitude_contDiff hF
  have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => oscillator τ z.2 *
      derivativeValue (YoungLog.amplitude F) (fun _ : Fin n => (1, 0)) z) :=
    ((oscillator_contDiff τ).comp contDiff_snd).mul
      (derivativeValue_contDiff hB _)
  have he : amplitudeIntegralDerivative F τ n =
      (fun a : ℝ => ∫ b : ℝ in Icc (-verticalRadius L) (verticalRadius L),
        oscillator τ b * derivativeValue (YoungLog.amplitude F)
          (fun _ : Fin n => (1, 0)) (a, b)) :=
    funext (amplitudeIntegralDerivative_eq_setIntegral hL hsupport τ n)
  rw [he]
  exact ContDiff.parametric_integral (𝕜 := ℝ) (μ := volume) (n := (⊤ : ℕ∞))
    (f := fun a b : ℝ => oscillator τ b * derivativeValue (YoungLog.amplitude F)
      (fun _ : Fin n => (1, 0)) (a, b))
    isCompact_Icc Subset.rfl isCompact_Icc.measure_lt_top.ne hg

/-- Actual parameter differentiation. The single derivative bound is used
only as the integrable majorant on the fixed finite b interval. -/
theorem amplitudeIntegralDerivative_hasDerivAt {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ)
    {K : ℝ} (hbound : ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ (n + 1) (YoungLog.amplitude F) z‖ ≤ K) (a : ℝ) :
    HasDerivAt (amplitudeIntegralDerivative F τ n)
      (amplitudeIntegralDerivative F τ (n + 1) a) a := by
  let J : Set ℝ := Icc (-verticalRadius L) (verticalRadius L)
  let D := fun i : ℕ => derivativeValue (YoungLog.amplitude F)
    (fun _ : Fin i => (1, 0))
  have hB := YoungLog.amplitude_contDiff hF
  have hc (i : ℕ) : Continuous (D i) := (derivativeValue_contDiff hB _).continuous
  have hv : Fin.cons (1, 0) (fun _ : Fin n => ((1, 0) : ℝ × ℝ)) =
      (fun _ : Fin (n + 1) => ((1, 0) : ℝ × ℝ)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hder (x b : ℝ) : HasDerivAt (fun y : ℝ => oscillator τ b * D n (y, b))
      (oscillator τ b * D (n + 1) (x, b)) x := by
    exact ((by simpa only [D, hv] using
      derivativeValue_hasDerivAt_left hB (fun _ : Fin n => (1, 0)) x b) :
        HasDerivAt (fun y : ℝ => D n (y, b)) (D (n + 1) (x, b)) x).const_mul _
  have hnorm (x b : ℝ) : ‖oscillator τ b * D (n + 1) (x, b)‖ ≤ K := by
    rw [norm_mul, oscillator_norm, one_mul]
    exact (derivativeValue_norm_le _ (by intro i; simp [Prod.norm_def]) _).trans
      (hbound (x, b))
  letI : IsFiniteMeasure (volume.restrict J) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict J) (s := Set.univ) (bound := fun _ : ℝ => K)
    (F := fun x b : ℝ => oscillator τ b * D n (x, b))
    (F' := fun x b : ℝ => oscillator τ b * D (n + 1) (x, b))
    (x₀ := a) Filter.univ_mem
    (Filter.Eventually.of_forall (fun x =>
      ((oscillator_continuous τ).mul ((hc n).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable))
    (((oscillator_continuous τ).mul ((hc n).comp
      (continuous_const.prodMk continuous_id))).integrableOn_Icc)
    (((oscillator_continuous τ).mul ((hc (n + 1)).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun b x _ => hnorm x b)) (integrable_const K)
    (Filter.Eventually.of_forall (fun b x _ => hder x b))
  have he (i : ℕ) : (fun x : ℝ => ∫ b : ℝ in J, oscillator τ b * D i (x, b)) =
      amplitudeIntegralDerivative F τ i := by
    funext x
    exact (amplitudeIntegralDerivative_eq_setIntegral hL hsupport τ i x).symm
  rw [he n] at h
  simpa only [← he (n + 1)] using h.2

theorem amplitudeIntegralDerivative_eq_zero_off_left {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (τ : ℝ) (n : ℕ) {a : ℝ}
    (ha : a ∉ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3)) :
    amplitudeIntegralDerivative F τ n a = 0 := by
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall (fun b => by
    change oscillator τ b *
      derivativeValue (YoungLog.amplitude F) (fun _ : Fin n => (1, 0)) (a, b) = 0
    rw [derivativeValue_eq_zero_off_box hL hsupport _ (by
      intro h
      exact ha h.1), mul_zero])

theorem amplitudeIntegralDerivative_tsupport_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ) :
    tsupport (amplitudeIntegralDerivative F τ n) ⊆
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
  apply closure_minimal _ isClosed_Icc
  intro a ha
  by_contra h
  exact ha (amplitudeIntegralDerivative_eq_zero_off_left hL hsupport τ n h)

theorem amplitudeIntegralDerivative_hasCompactSupport {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ) :
    HasCompactSupport (amplitudeIntegralDerivative F τ n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (amplitudeIntegralDerivative_tsupport_subset hL hsupport τ n)

theorem amplitudeIntegralDerivative_integrable {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ) :
    Integrable (amplitudeIntegralDerivative F τ n) :=
  (amplitudeIntegralDerivative_contDiff hL hF hsupport τ n).continuous.integrable_of_hasCompactSupport
    (amplitudeIntegralDerivative_hasCompactSupport hL hsupport τ n)

theorem amplitudeIntegral_contDiff {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) :
    ContDiff ℝ ∞ (amplitudeIntegral F τ) := by
  rw [← amplitudeIntegralDerivative_zero]
  exact amplitudeIntegralDerivative_contDiff hL hF hsupport τ 0

theorem amplitudeIntegral_hasCompactSupport {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) :
    HasCompactSupport (amplitudeIntegral F τ) := by
  rw [← amplitudeIntegralDerivative_zero]
  exact amplitudeIntegralDerivative_hasCompactSupport hL hsupport τ 0

/-- The enlarged horizontal interval has both the amplitude and its
actual first derivative equal to zero at its two endpoints. -/
theorem amplitudeIntegral_endpoints {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) :
    amplitudeIntegral F τ (-horizontalRadius L) = 0 ∧
    amplitudeIntegral F τ (horizontalRadius L) = 0 ∧
    deriv (amplitudeIntegral F τ) (-horizontalRadius L) = 0 ∧
    deriv (amplitudeIntegral F τ) (horizontalRadius L) = 0 := by
  have hsupport' : tsupport (amplitudeIntegral F τ) ⊆
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    rw [← amplitudeIntegralDerivative_zero]
    exact amplitudeIntegralDerivative_tsupport_subset hL hsupport τ 0
  have hleft : -horizontalRadius L ∉
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    intro h
    dsimp [horizontalRadius] at h
    linarith [h.1]
  have hright : horizontalRadius L ∉
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    intro h
    dsimp [horizontalRadius] at h
    linarith [h.2]
  have hf (a : ℝ) (ha : a ∉ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3)) :
      amplitudeIntegral F τ a = 0 := by
    by_contra hn
    exact ha (hsupport' (subset_tsupport _ hn))
  have hd (a : ℝ) (ha : a ∉ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3)) :
      deriv (amplitudeIntegral F τ) a = 0 := by
    by_contra hn
    exact ha (hsupport' (support_deriv_subset hn))
  exact ⟨hf _ hleft, hf _ hright, hd _ hleft, hd _ hright⟩

/-- Up to four a derivatives are the corresponding actual parameter
integrals. The bounds are on the original iterated Fréchet derivatives. -/
theorem amplitudeIntegral_iteratedDeriv_eq {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ)
    {K : ℝ} (hbound : ∀ i : ℕ, i ≤ 4 → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (YoungLog.amplitude F) z‖ ≤ K) :
    ∀ n : ℕ, n ≤ 4 →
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

/-- Two transverse integrations by parts applied to each a derivative.
The highest order is n+2, and therefore never exceeds four. -/
theorem amplitudeIntegralDerivative_norm_le {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ)
    {K : ℝ} (hbound : ∀ i : ℕ, i ≤ 4 → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (YoungLog.amplitude F) z‖ ≤ K)
    (n : ℕ) (hn : n ≤ 2) (a : ℝ) :
    ‖amplitudeIntegralDerivative F τ n a‖ ≤
      8 * verticalRadius L * K / (1 + |τ|) ^ 2 := by
  let v : Fin n → ℝ × ℝ := fun _ => (1, 0)
  let v₁ : Fin (n + 1) → ℝ × ℝ := Fin.cons (0, 1) v
  let v₂ : Fin (n + 1 + 1) → ℝ × ℝ := Fin.cons (0, 1) v₁
  let f := fun b : ℝ => derivativeValue (YoungLog.amplitude F) v (a, b)
  let f₁ := fun b : ℝ => derivativeValue (YoungLog.amplitude F) v₁ (a, b)
  let f₂ := fun b : ℝ => derivativeValue (YoungLog.amplitude F) v₂ (a, b)
  have hB := YoungLog.amplitude_contDiff hF
  have hv : ∀ i, ‖v i‖ ≤ 1 := by intro i; simp [v, Prod.norm_def]
  have hv₁ : ∀ i, ‖v₁ i‖ ≤ 1 := by
    intro i
    exact Fin.cases (by simp [v₁, Prod.norm_def]) (fun j => hv j) i
  have hv₂ : ∀ i, ‖v₂ i‖ ≤ 1 := by
    intro i
    exact Fin.cases (by simp [v₂, Prod.norm_def]) (fun j => hv₁ j) i
  have hf (b : ℝ) : HasDerivAt f (f₁ b) b :=
    derivativeValue_hasDerivAt_right hB v a b
  have hf₁ (b : ℝ) : HasDerivAt f₁ (f₂ b) b :=
    derivativeValue_hasDerivAt_right hB v₁ a b
  have hcont₂ : Continuous f₂ :=
    (derivativeValue_contDiff hB v₂).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hzero {j : ℕ} (w : Fin j → ℝ × ℝ) (b : ℝ)
      (hb : b ∉ Icc (-Real.log L) (Real.log L)) :
      derivativeValue (YoungLog.amplitude F) w (a, b) = 0 :=
    derivativeValue_eq_zero_off_box hL hsupport w (fun h => hb h.2)
  have hb_lo : -verticalRadius L ∉ Icc (-Real.log L) (Real.log L) := by
    intro h
    dsimp [verticalRadius] at h
    linarith [h.1]
  have hb_hi : verticalRadius L ∉ Icc (-Real.log L) (Real.log L) := by
    intro h
    dsimp [verticalRadius] at h
    linarith [h.2]
  have h₀ (b : ℝ) : ‖f b‖ ≤ K :=
    (derivativeValue_norm_le v hv (a, b)).trans (hbound n (by omega) (a, b))
  have h₂ (b : ℝ) : ‖f₂ b‖ ≤ K :=
    (derivativeValue_norm_le v₂ hv₂ (a, b)).trans
      (hbound (n + 1 + 1) (by omega) (a, b))
  have he : amplitudeIntegralDerivative F τ n a =
      ∫ b in -verticalRadius L..verticalRadius L, oscillator τ b * f b := by
    exact (intervalIntegral.integral_eq_integral_of_support_subset
      (derivativeValue_right_support hL hsupport v a τ)).symm
  rw [he]
  have hi := norm_integral_le_one_add_abs_sq (τ := τ)
    (fun b _ => hf b) (fun b _ => hf₁ b) hcont₂.continuousOn
    (hzero v _ hb_lo) (hzero v _ hb_hi) (hzero v₁ _ hb_lo) (hzero v₁ _ hb_hi)
    (fun b _ => h₀ b) (fun b _ => h₂ b)
  calc
    _ ≤ 2 * (K + K) * |verticalRadius L - -verticalRadius L| / (1 + |τ|) ^ 2 := hi
    _ = _ := by
      rw [abs_of_nonneg (by linarith [verticalRadius_pos hL] :
        0 ≤ verticalRadius L - -verticalRadius L)]
      ring

/-- A fixed support turns the global supremum bound into an actual L¹
bound. The integral is over the whole real line. -/
theorem amplitudeIntegralDerivative_integral_norm_le {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupport : SupportedInPositiveBox L F) (τ : ℝ) (n : ℕ)
    {K : ℝ} (hbound : ∀ a : ℝ, ‖amplitudeIntegralDerivative F τ n a‖ ≤ K) :
    (∫ a : ℝ, ‖amplitudeIntegralDerivative F τ n a‖) ≤
      2 * horizontalRadius L * K := by
  have hs : Function.support (fun a : ℝ => ‖amplitudeIntegralDerivative F τ n a‖) ⊆
      Ioc (-horizontalRadius L) (horizontalRadius L) := by
    intro a ha
    have hn : amplitudeIntegralDerivative F τ n a ≠ 0 := by
      intro h
      exact ha (by
        change ‖amplitudeIntegralDerivative F τ n a‖ = 0
        rw [h, norm_zero])
    have hm := amplitudeIntegralDerivative_tsupport_subset hL hsupport τ n
      (subset_tsupport _ hn)
    constructor <;> dsimp [horizontalRadius] <;> linarith [hm.1, hm.2]
  have hab : -horizontalRadius L ≤ horizontalRadius L :=
    by linarith [horizontalRadius_pos hL]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  calc
    _ ≤ ∫ _a in -horizontalRadius L..horizontalRadius L, K :=
      intervalIntegral.integral_mono_on hab
        ((amplitudeIntegralDerivative_contDiff hL hF hsupport τ n).continuous.norm.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun a _ => hbound a)
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

/-- The common constant is selected before F, M and τ. Both the actual
supremum and L¹ bounds hold for orders zero, one and two. -/
theorem amplitudeIntegral_two_derivatives_bounded (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ 4 → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ τ : ℝ, ∀ n : ℕ, n ≤ 2 →
        Integrable (iteratedDeriv n (amplitudeIntegral F τ)) ∧
        (∀ a : ℝ, ‖iteratedDeriv n (amplitudeIntegral F τ) a‖ ≤
          C * M / (1 + |τ|) ^ 2) ∧
        (∫ a : ℝ, ‖iteratedDeriv n (amplitudeIntegral F τ) a‖) ≤
          C * M / (1 + |τ|) ^ 2 := by
  obtain ⟨C₀, hC₀, hB⟩ := YoungLog.amplitude_four_derivatives_bounded L hL
  let C₁ : ℝ := 8 * verticalRadius L * C₀
  have hC₁ : 0 < C₁ := by
    have := verticalRadius_pos hL
    dsimp [C₁]
    positivity
  refine ⟨C₁ * (1 + 2 * horizontalRadius L), by
    have := horizontalRadius_pos hL
    positivity, ?_⟩
  intro F hF hsupport M hM hbound τ n hn
  have hboundB := hB F hF hsupport M hM hbound
  rw [amplitudeIntegral_iteratedDeriv_eq hL hF hsupport τ hboundB n (by omega)]
  have hs (a : ℝ) : ‖amplitudeIntegralDerivative F τ n a‖ ≤
      C₁ * M / (1 + |τ|) ^ 2 := by
    convert amplitudeIntegralDerivative_norm_le hL hF hsupport τ hboundB n hn a using 1
    dsimp [C₁]
    ring
  have hCsup : C₁ ≤ C₁ * (1 + 2 * horizontalRadius L) := by
    have := horizontalRadius_pos hL
    nlinarith
  have hCint : 2 * horizontalRadius L * C₁ ≤ C₁ * (1 + 2 * horizontalRadius L) := by
    nlinarith
  refine ⟨amplitudeIntegralDerivative_integrable hL hF hsupport τ n, ?_, ?_⟩
  · intro a
    exact (hs a).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCsup hM) (sq_nonneg _))
  · calc
      _ ≤ 2 * horizontalRadius L * (C₁ * M / (1 + |τ|) ^ 2) :=
        amplitudeIntegralDerivative_integral_norm_le hL hF hsupport τ n hs
      _ = (2 * horizontalRadius L * C₁) * M / (1 + |τ|) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCint hM) (sq_nonneg _)

theorem amplitudeIntegral_support_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (τ : ℝ) :
    Function.support (amplitudeIntegral F τ) ⊆
      Ioc (-horizontalRadius L) (horizontalRadius L) := by
  intro a ha
  have hs : tsupport (amplitudeIntegral F τ) ⊆
      Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    rw [← amplitudeIntegralDerivative_zero]
    exact amplitudeIntegralDerivative_tsupport_subset hL hsupport τ 0
  have hm := hs (subset_tsupport _ ha)
  constructor <;> dsimp [horizontalRadius] <;> linarith [hm.1, hm.2]

/-- The interface for the one-dimensional logarithmic oscillation bound:
the function and its two literal derivatives have a common supremum bound,
and the endpoints and finite support are those of the actual integral. -/
theorem amplitudeIntegral_oscillation_data (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ 4 → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ τ : ℝ,
        ContDiff ℝ 2 (amplitudeIntegral F τ) ∧
        Function.support (amplitudeIntegral F τ) ⊆
          Ioc (-horizontalRadius L) (horizontalRadius L) ∧
        amplitudeIntegral F τ (-horizontalRadius L) = 0 ∧
        amplitudeIntegral F τ (horizontalRadius L) = 0 ∧
        deriv (amplitudeIntegral F τ) (-horizontalRadius L) = 0 ∧
        deriv (amplitudeIntegral F τ) (horizontalRadius L) = 0 ∧
        ∀ a : ℝ,
          ‖amplitudeIntegral F τ a‖ ≤ C * M / (1 + |τ|) ^ 2 ∧
          ‖deriv (amplitudeIntegral F τ) a‖ ≤ C * M / (1 + |τ|) ^ 2 ∧
          ‖deriv (deriv (amplitudeIntegral F τ)) a‖ ≤ C * M / (1 + |τ|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := amplitudeIntegral_two_derivatives_bounded L hL
  refine ⟨C, hC, ?_⟩
  intro F hF hsupport M hM hbound τ
  obtain ⟨hleft, hright, hleft_deriv, hright_deriv⟩ := amplitudeIntegral_endpoints hL hsupport τ
  refine ⟨(amplitudeIntegral_contDiff hL hF hsupport τ).of_le (by simp),
    amplitudeIntegral_support_subset hL hsupport τ,
    hleft, hright, hleft_deriv, hright_deriv, ?_⟩
  intro a
  have hzero := (hb F hF hsupport M hM hbound τ 0 (by omega)).2.1 a
  have hone := (hb F hF hsupport M hM hbound τ 1 (by omega)).2.1 a
  have htwo := (hb F hF hsupport M hM hbound τ 2 (by omega)).2.1 a
  refine ⟨?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_zero] using hzero
  · simpa only [iteratedDeriv_one] using hone
  · simpa only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,
      iteratedDeriv_one, iteratedDeriv_zero]
      using htwo

#print axioms derivativeValue
#print axioms derivativeValue_contDiff
#print axioms derivativeValue_norm_le
#print axioms derivativeValue_hasDerivAt_left
#print axioms derivativeValue_hasDerivAt_right
#print axioms oscillator_contDiff
#print axioms horizontalRadius
#print axioms verticalRadius
#print axioms horizontalRadius_pos
#print axioms verticalRadius_pos
#print axioms amplitudeIntegral
#print axioms amplitudeIntegralDerivative
#print axioms amplitudeIntegralDerivative_zero
#print axioms derivativeValue_eq_zero_off_box
#print axioms derivativeValue_right_support
#print axioms amplitudeIntegralDerivative_eq_setIntegral
#print axioms amplitudeIntegralDerivative_contDiff
#print axioms amplitudeIntegralDerivative_hasDerivAt
#print axioms amplitudeIntegralDerivative_eq_zero_off_left
#print axioms amplitudeIntegralDerivative_tsupport_subset
#print axioms amplitudeIntegralDerivative_hasCompactSupport
#print axioms amplitudeIntegralDerivative_integrable
#print axioms amplitudeIntegral_contDiff
#print axioms amplitudeIntegral_hasCompactSupport
#print axioms amplitudeIntegral_endpoints
#print axioms amplitudeIntegral_iteratedDeriv_eq
#print axioms amplitudeIntegralDerivative_norm_le
#print axioms amplitudeIntegralDerivative_integral_norm_le
#print axioms amplitudeIntegral_two_derivatives_bounded
#print axioms amplitudeIntegral_support_subset
#print axioms amplitudeIntegral_oscillation_data

end EllipticFirstMoment.YoungTransverse
