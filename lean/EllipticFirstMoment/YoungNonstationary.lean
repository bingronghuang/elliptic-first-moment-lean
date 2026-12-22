import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Two integrations by parts for the actual logarithmic cubic phase

This module derives the integration identities from the interval-integral
fundamental theorem; no integration-by-parts identity or oscillatory estimate
is a hypothesis. The final phase is α exp(3x) + tx. The amplitude is given
together with its actual first two derivatives, with a continuous second
derivative. Vanishing of the amplitude and its first derivative at both
endpoints removes the two boundary terms.

This source is awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Interval

/-- The explicit amplitude left by two integrations by parts. -/
noncomputable def youngTwiceRemainder (a₀ a₁ a₂ d₀ d₁ d₂ : ℂ) : ℂ :=
  a₂ / d₀ ^ 2 - 3 * a₁ * d₁ / d₀ ^ 3 - a₀ * d₂ / d₀ ^ 3 +
    3 * a₀ * d₁ ^ 2 / d₀ ^ 4

private theorem young_ibp_once {a b : ℝ}
    (E D B B₁ : ℝ → ℂ)
    (hE : ∀ x ∈ uIcc a b, HasDerivAt E (E x * D x * Complex.I) x)
    (hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x)
    (hEi : IntervalIntegrable (fun x => E x * D x * Complex.I) volume a b)
    (hBi : IntervalIntegrable B₁ volume a b)
    (ha : B a = 0) (hb : B b = 0) :
    (∫ x in a..b, E x * (D x * B x)) =
      Complex.I * ∫ x in a..b, E x * B₁ x := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hE hBi hEi
  calc
    (∫ x in a..b, E x * (D x * B x)) =
        -Complex.I * ∫ x in a..b, B x * (E x * D x * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring_nf <;> simp [Complex.I_sq]
    _ = Complex.I * ∫ x in a..b, E x * B₁ x := by
      rw [hparts, ha, hb]
      simp only [zero_mul, sub_self, zero_sub, neg_mul_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact mul_comm _ _

/-- The two quotient differentiations used by the second integration. -/
theorem young_quotient_three_hasDerivAt
    {A A₁ A₂ D D₁ D₂ : ℝ → ℂ} {x : ℝ}
    (hA : HasDerivAt A (A₁ x) x) (hA₁ : HasDerivAt A₁ (A₂ x) x)
    (hD : HasDerivAt D (D₁ x) x) (hD₁ : HasDerivAt D₁ (D₂ x) x)
    (hD0 : D x ≠ 0) :
    HasDerivAt (fun y => (A₁ y * D y - A y * D₁ y) / D y ^ 3)
      (youngTwiceRemainder (A x) (A₁ x) (A₂ x) (D x) (D₁ x) (D₂ x)) x := by
  convert! ((hA₁.mul hD).sub (hA.mul hD₁)).div (hD.pow 3) (pow_ne_zero 3 hD0) using 1
  dsimp [youngTwiceRemainder]
  norm_num
  field_simp [hD0]
  <;> ring

/-- Exact twofold integration by parts. The differentiability hypotheses
are ordinary first and second derivatives, not integral identities. -/
theorem young_integral_twice_ibp {a b : ℝ}
    (E D D₁ D₂ A A₁ A₂ : ℝ → ℂ)
    (hE : ∀ x ∈ uIcc a b, HasDerivAt E (E x * D x * Complex.I) x)
    (hD : ∀ x ∈ uIcc a b, HasDerivAt D (D₁ x) x)
    (hD₁ : ∀ x ∈ uIcc a b, HasDerivAt D₁ (D₂ x) x)
    (hD₂ : ContinuousOn D₂ (uIcc a b))
    (hD0 : ∀ x ∈ uIcc a b, D x ≠ 0)
    (hA : ∀ x ∈ uIcc a b, HasDerivAt A (A₁ x) x)
    (hA₁ : ∀ x ∈ uIcc a b, HasDerivAt A₁ (A₂ x) x)
    (hA₂ : ContinuousOn A₂ (uIcc a b))
    (hAa : A a = 0) (hAb : A b = 0)
    (hA₁a : A₁ a = 0) (hA₁b : A₁ b = 0) :
    (∫ x in a..b, E x * A x) =
      -(∫ x in a..b,
        E x * youngTwiceRemainder (A x) (A₁ x) (A₂ x) (D x) (D₁ x) (D₂ x)) := by
  let B : ℝ → ℂ := fun x => A x / D x
  let B₁ : ℝ → ℂ := fun x => (A₁ x * D x - A x * D₁ x) / D x ^ 2
  let C : ℝ → ℂ := fun x => (A₁ x * D x - A x * D₁ x) / D x ^ 3
  let C₁ : ℝ → ℂ := fun x =>
    youngTwiceRemainder (A x) (A₁ x) (A₂ x) (D x) (D₁ x) (D₂ x)
  have hEc : ContinuousOn E (uIcc a b) :=
    fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (uIcc a b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hD₁c : ContinuousOn D₁ (uIcc a b) :=
    fun x hx => (hD₁ x hx).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (uIcc a b) :=
    fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hA₁c : ContinuousOn A₁ (uIcc a b) :=
    fun x hx => (hA₁ x hx).continuousAt.continuousWithinAt
  have hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x := by
    intro x hx
    simpa only [B, B₁] using! (hA x hx).div (hD x hx) (hD0 x hx)
  have hC : ∀ x ∈ uIcc a b, HasDerivAt C (C₁ x) x := by
    intro x hx
    exact young_quotient_three_hasDerivAt (hA x hx) (hA₁ x hx)
      (hD x hx) (hD₁ x hx) (hD0 x hx)
  have hB₁c : ContinuousOn B₁ (uIcc a b) :=
    ((hA₁c.mul hDc).sub (hAc.mul hD₁c)).div (hDc.pow 2)
      (fun x hx => pow_ne_zero 2 (hD0 x hx))
  have hC₁c : ContinuousOn C₁ (uIcc a b) := by
    dsimp only [C₁, youngTwiceRemainder]
    exact (((hA₂.div (hDc.pow 2) (fun x hx => pow_ne_zero 2 (hD0 x hx))).sub
      (((continuousOn_const.mul hA₁c).mul hD₁c).div (hDc.pow 3)
        (fun x hx => pow_ne_zero 3 (hD0 x hx)))).sub
      ((hAc.mul hD₂).div (hDc.pow 3) (fun x hx => pow_ne_zero 3 (hD0 x hx)))).add
      (((continuousOn_const.mul hAc).mul (hD₁c.pow 2)).div (hDc.pow 4)
        (fun x hx => pow_ne_zero 4 (hD0 x hx)))
  have hEi : IntervalIntegrable (fun x => E x * D x * Complex.I) volume a b :=
    ((hEc.mul hDc).mul continuousOn_const).intervalIntegrable
  have hfirst : (∫ x in a..b, E x * A x) =
      Complex.I * ∫ x in a..b, E x * B₁ x := by
    calc
      _ = ∫ x in a..b, E x * (D x * B x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only [B]
        field_simp [hD0 x hx]
        <;> ring
      _ = _ := young_ibp_once E D B B₁ hE hB hEi hB₁c.intervalIntegrable
        (by simp [B, hAa]) (by simp [B, hAb])
  have hsecond : (∫ x in a..b, E x * B₁ x) =
      Complex.I * ∫ x in a..b, E x * C₁ x := by
    calc
      _ = ∫ x in a..b, E x * (D x * C x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only [B₁, C]
        field_simp [hD0 x hx]
        <;> ring
      _ = _ := young_ibp_once E D C C₁ hE hC hEi hC₁c.intervalIntegrable
        (by simp [C, hAa, hA₁a]) (by simp [C, hAb, hA₁b])
  rw [hfirst, hsecond, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- A pointwise version of the constants 4, 36 and 144 in the proof note. -/
theorem youngTwiceRemainder_norm_le (a₀ a₁ a₂ d₀ d₁ d₂ : ℂ)
    {T : ℝ} (hT : 0 < T) (hd₀ : T / 2 ≤ ‖d₀‖)
    (hd₁ : ‖d₁‖ ≤ 3 * T / 2) (hd₂ : ‖d₂‖ ≤ 9 * T / 2) :
    ‖youngTwiceRemainder a₀ a₁ a₂ d₀ d₁ d₂‖ ≤
      (4 * ‖a₂‖ + 36 * ‖a₁‖ + 144 * ‖a₀‖) / T ^ 2 := by
  have hdpos : 0 < ‖d₀‖ := lt_of_lt_of_le (half_pos hT) hd₀
  have hdne : d₀ ≠ 0 := norm_pos_iff.mp hdpos
  have hi : ‖d₀⁻¹‖ ≤ 2 / T := by
    rw [norm_inv, inv_eq_one_div]
    apply (div_le_iff₀ hdpos).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hT).mpr
    nlinarith
  have hr₁ : ‖d₁ / d₀‖ ≤ 3 := by
    rw [norm_div]
    apply (div_le_iff₀ hdpos).mpr
    nlinarith
  have hr₂ : ‖d₂ / d₀‖ ≤ 9 := by
    rw [norm_div]
    apply (div_le_iff₀ hdpos).mpr
    nlinarith
  have hi2 : ‖d₀⁻¹‖ ^ 2 ≤ 4 / T ^ 2 := by
    calc
      _ ≤ (2 / T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ = _ := by ring
  have ht₁ : ‖(3 : ℂ) * a₁ * (d₁ / d₀)‖ ≤ 9 * ‖a₁‖ := by
    calc
      _ = 3 * ‖a₁‖ * ‖d₁ / d₀‖ := by norm_num [norm_mul]
      _ ≤ 3 * ‖a₁‖ * 3 := mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ = _ := by ring
  have ht₂ : ‖a₀ * (d₂ / d₀)‖ ≤ 9 * ‖a₀‖ := by
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hr₂ (norm_nonneg a₀)]
  have ht₃ : ‖(3 : ℂ) * a₀ * (d₁ / d₀) ^ 2‖ ≤ 27 * ‖a₀‖ := by
    calc
      _ = 3 * ‖a₀‖ * ‖d₁ / d₀‖ ^ 2 := by norm_num [norm_mul, norm_pow]
      _ ≤ 3 * ‖a₀‖ * 3 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr₁ 2) (by positivity)
      _ = _ := by ring
  have hinner :
      ‖a₂ - 3 * a₁ * (d₁ / d₀) - a₀ * (d₂ / d₀) +
        3 * a₀ * (d₁ / d₀) ^ 2‖ ≤ ‖a₂‖ + 9 * ‖a₁‖ + 36 * ‖a₀‖ := by
    have h₁ := norm_sub_le a₂ (3 * a₁ * (d₁ / d₀))
    have h₂ := norm_sub_le (a₂ - 3 * a₁ * (d₁ / d₀)) (a₀ * (d₂ / d₀))
    have h₃ := norm_add_le (a₂ - 3 * a₁ * (d₁ / d₀) - a₀ * (d₂ / d₀))
      (3 * a₀ * (d₁ / d₀) ^ 2)
    linarith
  have heq : youngTwiceRemainder a₀ a₁ a₂ d₀ d₁ d₂ =
      d₀⁻¹ ^ 2 * (a₂ - 3 * a₁ * (d₁ / d₀) - a₀ * (d₂ / d₀) +
        3 * a₀ * (d₁ / d₀) ^ 2) := by
    dsimp [youngTwiceRemainder]
    field_simp [hdne]
    <;> ring
  rw [heq, norm_mul, norm_pow]
  calc
    _ ≤ (4 / T ^ 2) * (‖a₂‖ + 9 * ‖a₁‖ + 36 * ‖a₀‖) :=
      mul_le_mul hi2 hinner (norm_nonneg _) (by positivity)
    _ = _ := by ring

noncomputable def youngLogPhase (α t x : ℝ) : ℝ := α * Real.exp (3 * x) + t * x

noncomputable def youngLogSlope (α t x : ℝ) : ℝ := 3 * α * Real.exp (3 * x) + t

noncomputable def youngLogExponential (α t x : ℝ) : ℂ :=
  Complex.exp ((youngLogPhase α t x : ℂ) * Complex.I)

theorem youngLogPhase_hasDerivAt (α t x : ℝ) :
    HasDerivAt (youngLogPhase α t) (youngLogSlope α t x) x := by
  unfold youngLogPhase youngLogSlope
  convert (((hasDerivAt_id x).const_mul 3).exp.const_mul α).add
    ((hasDerivAt_id x).const_mul t) using 1 <;>
    (try funext y) <;>
    (try simp only [Pi.add_apply, id_eq, mul_one]) <;> ring

theorem youngLogSlope_hasDerivAt (α t x : ℝ) :
    HasDerivAt (youngLogSlope α t) (9 * α * Real.exp (3 * x)) x := by
  unfold youngLogSlope
  convert (((hasDerivAt_id x).const_mul 3).exp.const_mul (3 * α)).add_const t
    using 1 <;> (try simp only [id_eq, mul_one]) <;> ring

theorem youngLogSlope_deriv_hasDerivAt (α x : ℝ) :
    HasDerivAt (fun y => 9 * α * Real.exp (3 * y))
      (27 * α * Real.exp (3 * x)) x := by
  convert ((hasDerivAt_id x).const_mul 3).exp.const_mul (9 * α) using 1 <;>
    (try simp only [id_eq, mul_one]) <;> ring

theorem youngLogExponential_hasDerivAt (α t x : ℝ) :
    HasDerivAt (youngLogExponential α t)
      (youngLogExponential α t x * (youngLogSlope α t x : ℂ) * Complex.I) x := by
  simpa only [youngLogExponential, mul_assoc] using!
    ((youngLogPhase_hasDerivAt α t x).ofReal_comp.mul_const Complex.I).cexp

theorem youngLogExponential_norm (α t x : ℝ) : ‖youngLogExponential α t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Uniform slope bounds in the far region, for both signs of α and t. -/
theorem youngLogSlope_far_bounds {α t b x : ℝ} (hxb : x ≤ b)
    (hfar : 6 * Real.exp (3 * b) * (1 + |α|) < |t|) :
    0 < |t| ∧ |t| / 2 ≤ |youngLogSlope α t x| ∧
      |9 * α * Real.exp (3 * x)| ≤ 3 * |t| / 2 ∧
      |27 * α * Real.exp (3 * x)| ≤ 9 * |t| / 2 := by
  have heb : 0 < Real.exp (3 * b) := Real.exp_pos _
  have hex : 0 < Real.exp (3 * x) := Real.exp_pos _
  have hT : 0 < |t| := lt_trans (by positivity) hfar
  have he : Real.exp (3 * x) ≤ Real.exp (3 * b) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod := mul_le_mul_of_nonneg_left he (abs_nonneg α)
  have hα : |α| * Real.exp (3 * x) < |t| / 6 := by nlinarith
  have hd : |3 * α * Real.exp (3 * x)| ≤ |t| / 2 := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_pos hex]
    nlinarith
  have htriangle : |t| ≤ |youngLogSlope α t x| + |3 * α * Real.exp (3 * x)| := by
    calc
      |t| = |youngLogSlope α t x - 3 * α * Real.exp (3 * x)| := by
        congr 1
        dsimp [youngLogSlope]
        ring
      _ ≤ _ := abs_sub _ _
  refine ⟨hT, by linarith, ?_, ?_⟩
  · simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), abs_of_pos hex]
    nlinarith
  · simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27), abs_of_pos hex]
    nlinarith

/-- The actual exponential phase, with its computed denominator derivatives. -/
theorem youngLogExponential_twice_ibp {a b α t : ℝ}
    (A A₁ A₂ : ℝ → ℂ)
    (hA : ∀ x ∈ uIcc a b, HasDerivAt A (A₁ x) x)
    (hA₁ : ∀ x ∈ uIcc a b, HasDerivAt A₁ (A₂ x) x)
    (hA₂ : ContinuousOn A₂ (uIcc a b))
    (hD0 : ∀ x ∈ uIcc a b, youngLogSlope α t x ≠ 0)
    (hAa : A a = 0) (hAb : A b = 0)
    (hA₁a : A₁ a = 0) (hA₁b : A₁ b = 0) :
    (∫ x in a..b, youngLogExponential α t x * A x) =
      -(∫ x in a..b, youngLogExponential α t x *
        youngTwiceRemainder (A x) (A₁ x) (A₂ x) (youngLogSlope α t x)
          (9 * α * Real.exp (3 * x)) (27 * α * Real.exp (3 * x))) := by
  apply young_integral_twice_ibp
  · intro x _
    exact youngLogExponential_hasDerivAt α t x
  · intro x _
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using!
      (youngLogSlope_hasDerivAt α t x).ofReal_comp
  · intro x _
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using!
      (youngLogSlope_deriv_hasDerivAt α x).ofReal_comp
  · fun_prop
  · intro x hx
    exact Complex.ofReal_ne_zero.mpr (hD0 x hx)
  · exact hA
  · exact hA₁
  · exact hA₂
  · exact hAa
  · exact hAb
  · exact hA₁a
  · exact hA₁b

/-- The far-region estimate uses only the first two amplitude derivatives.
The real integral on the right is a finite weighted L1 derivative norm. -/
theorem youngLogExponential_far_norm_le {a b α t : ℝ} (hab : a ≤ b)
    (hfar : 6 * Real.exp (3 * b) * (1 + |α|) < |t|)
    (A A₁ A₂ : ℝ → ℂ)
    (hA : ∀ x ∈ uIcc a b, HasDerivAt A (A₁ x) x)
    (hA₁ : ∀ x ∈ uIcc a b, HasDerivAt A₁ (A₂ x) x)
    (hA₂ : ContinuousOn A₂ (uIcc a b))
    (hAa : A a = 0) (hAb : A b = 0)
    (hA₁a : A₁ a = 0) (hA₁b : A₁ b = 0) :
    ‖∫ x in a..b, youngLogExponential α t x * A x‖ ≤
      (∫ x in a..b, 4 * ‖A₂ x‖ + 36 * ‖A₁ x‖ + 144 * ‖A x‖) / |t| ^ 2 := by
  have hbnd (x : ℝ) (hx : x ∈ uIcc a b) :=
    youngLogSlope_far_bounds ((uIcc_of_le hab ▸ hx).2) hfar
  have hD0 : ∀ x ∈ uIcc a b, youngLogSlope α t x ≠ 0 := by
    intro x hx hz
    have h := hbnd x hx
    rw [hz, abs_zero] at h
    linarith [h.1, h.2.1]
  rw [youngLogExponential_twice_ibp A A₁ A₂ hA hA₁ hA₂ hD0 hAa hAb hA₁a hA₁b,
    norm_neg]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · exact Filter.Eventually.of_forall (fun x hx => by
      have hxu : x ∈ uIcc a b := by
        simpa only [uIcc_of_le hab] using (show x ∈ Icc a b from ⟨hx.1.le, hx.2⟩)
      have h := hbnd x hxu
      rw [norm_mul, youngLogExponential_norm, one_mul]
      apply youngTwiceRemainder_norm_le _ _ _ _ _ _ h.1
      · simpa only [Complex.norm_real, Real.norm_eq_abs] using h.2.1
      · have hC : ‖((9 * α * Real.exp (3 * x) : ℝ) : ℂ)‖ ≤ 3 * |t| / 2 := by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using h.2.2.1
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hC
      · have hC : ‖((27 * α * Real.exp (3 * x) : ℝ) : ℂ)‖ ≤ 9 * |t| / 2 := by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using h.2.2.2
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hC)
  · have hAc : ContinuousOn A (uIcc a b) :=
      fun x hx => (hA x hx).continuousAt.continuousWithinAt
    have hA₁c : ContinuousOn A₁ (uIcc a b) :=
      fun x hx => (hA₁ x hx).continuousAt.continuousWithinAt
    exact (((continuousOn_const.mul hA₂.norm).add
      (continuousOn_const.mul hA₁c.norm)).add
      (continuousOn_const.mul hAc.norm)).div_const (|t| ^ 2) |>.intervalIntegrable

/-- The far-region estimate for a literal C² amplitude and its actual derivatives. -/
theorem youngLogExponential_far_norm_le_of_contDiff {a b α t : ℝ} (hab : a ≤ b)
    (hfar : 6 * Real.exp (3 * b) * (1 + |α|) < |t|)
    (A : ℝ → ℂ) (hA : ContDiff ℝ 2 A)
    (hAa : A a = 0) (hAb : A b = 0)
    (hA₁a : deriv A a = 0) (hA₁b : deriv A b = 0) :
    ‖∫ x in a..b, youngLogExponential α t x * A x‖ ≤
      (∫ x in a..b, 4 * ‖deriv (deriv A) x‖ +
        36 * ‖deriv A x‖ + 144 * ‖A x‖) / |t| ^ 2 := by
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hA₁ : ContDiff ℝ 1 (deriv A) := hA.deriv'
  exact youngLogExponential_far_norm_le hab hfar A (deriv A) (deriv (deriv A))
    (fun x _ => (hAd x).hasDerivAt)
    (fun x _ => (hA.differentiable_deriv_two x).hasDerivAt)
    hA₁.continuous_deriv_one.continuousOn hAa hAb hA₁a hA₁b

#print axioms young_quotient_three_hasDerivAt
#print axioms young_integral_twice_ibp
#print axioms youngTwiceRemainder_norm_le
#print axioms youngLogPhase_hasDerivAt
#print axioms youngLogSlope_hasDerivAt
#print axioms youngLogSlope_deriv_hasDerivAt
#print axioms youngLogExponential_hasDerivAt
#print axioms youngLogExponential_norm
#print axioms youngLogSlope_far_bounds
#print axioms youngLogExponential_twice_ibp
#print axioms youngLogExponential_far_norm_le
#print axioms youngLogExponential_far_norm_le_of_contDiff

end EllipticFirstMoment
