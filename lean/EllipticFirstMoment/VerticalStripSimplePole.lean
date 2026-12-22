import EllipticFirstMoment.VerticalPoleIntegral
import EllipticFirstMoment.VerticalStripContour

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! # A vertical contour criterion with one simple pole

Suppose `f s = g s + r / (s - 1)` away from `1`, with `g` entire.
The pole on a horizontal segment has norm at most its length times
`norm r / abs T`. Its upper and lower horizontal integrals therefore
tend to zero. Cauchy's theorem on finite rectangles can consequently
be combined with the symmetric pole limits proved in
`VerticalPoleIntegral`.

The final theorem assumes integrability only for the two vertical
restrictions of the original function `f`, and assumes that the two
horizontal integrals of `f` tend to zero. These are explicit application
conditions, still to be proved for the actual Mellin integrand. No
infinite vertical integral or absolute integrability of the regular
part `g` is used.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter
open scoped Topology

theorem horizontal_simple_pole_norm_le (r : ℂ) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖r / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)‖ ≤ ‖r‖ / |t| := by
  rw [norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg r) (abs_pos.mpr ht)
  simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I - 1)

/-- The pole alone has an explicit horizontal `1 / |t|` bound. -/
theorem horizontal_simple_pole_integral_norm_le (a b : ℝ) (r : ℂ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖∫ σ : ℝ in a..b, r / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)‖ ≤
      (‖r‖ / |t|) * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro σ _
  exact horizontal_simple_pole_norm_le r σ ht

theorem horizontal_simple_pole_tendsto_zero (a b : ℝ) (r : ℂ) :
    Tendsto (fun T : ℝ =>
      ∫ σ : ℝ in a..b, r / ((σ : ℂ) + (T : ℂ) * Complex.I - 1))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun T : ℝ => (‖r‖ / T) * |b - a|) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv.const_mul ‖r‖).mul_const |b - a|
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simpa only [abs_of_pos hT] using
    horizontal_simple_pole_integral_norm_le a b r hT.ne'

theorem horizontal_simple_pole_neg_tendsto_zero (a b : ℝ) (r : ℂ) :
    Tendsto (fun T : ℝ =>
      ∫ σ : ℝ in a..b, r / ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - 1))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun T : ℝ => (‖r‖ / T) * |b - a|) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv.const_mul ‖r‖).mul_const |b - a|
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simpa only [abs_neg, abs_of_pos hT] using
    horizontal_simple_pole_integral_norm_le a b r (neg_ne_zero.mpr hT.ne')

/-- Finite interval decomposition along any continuous path avoiding the
pole. The needed finite integrability follows from the regular part and
the pole; it is not an additional hypothesis on `f`. -/
theorem simple_pole_regular_part_intervalIntegral
    {f g : ℂ → ℂ} {r : ℂ} (hg : Continuous g)
    (heq : ∀ s : ℂ, s ≠ 1 → f s = g s + r / (s - 1))
    (z : ℝ → ℂ) (hz : Continuous z) (hne : ∀ t : ℝ, z t ≠ 1) (A B : ℝ) :
    (∫ t : ℝ in A..B, g (z t)) =
      (∫ t : ℝ in A..B, f (z t)) - (∫ t : ℝ in A..B, r / (z t - 1)) := by
  have hnum : Continuous (fun _ : ℝ => r) := continuous_const
  have hden : Continuous (fun t : ℝ => z t - (1 : ℂ)) :=
    hz.sub (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
  have hp : Continuous (fun t : ℝ => r / (z t - 1)) :=
    hnum.div₀ hden (fun t : ℝ => sub_ne_zero.mpr (hne t))
  have hsum : (∫ t : ℝ in A..B, f (z t)) =
      (∫ t : ℝ in A..B, g (z t)) + (∫ t : ℝ in A..B, r / (z t - 1)) := by
    calc
      _ = ∫ t : ℝ in A..B, g (z t) + r / (z t - 1) :=
        intervalIntegral.integral_congr (fun t _ => heq (z t) (hne t))
      _ = _ := intervalIntegral.integral_add ((hg.comp hz).intervalIntegrable A B)
        (hp.intervalIntegrable A B)
  exact (eq_sub_iff_add_eq).mpr hsum.symm

/-- Cauchy's finite rectangle theorem identifies symmetric vertical
limits of an entire function. No infinite-line integrability is used. -/
theorem entire_vertical_symmetric_limits_eq {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (a b : ℝ) {A B : ℂ}
    (hla : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      g ((a : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 A))
    (hlb : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      g ((b : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 B))
    (hht : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      g ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0))
    (hhb : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) : A = B := by
  let boundary : ℝ → ℂ := fun T =>
    (∫ σ : ℝ in a..b, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ σ : ℝ in a..b, g ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t : ℝ in -T..T, g ((b : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t : ℝ in -T..T, g ((a : ℂ) + (t : ℂ) * Complex.I))
  have hboundary (T : ℝ) : boundary T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
      ((b : ℂ) + (T : ℂ) * Complex.I) ∅ countable_empty
      hg.continuous.continuousOn (fun z _ => hg z)
    simpa only [boundary, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add, smul_eq_mul] using h
  have hlim : Tendsto boundary atTop (𝓝 (Complex.I * B - Complex.I * A)) := by
    simpa [boundary] using
      ((hhb.sub hht).add (hlb.const_mul Complex.I)).sub (hla.const_mul Complex.I)
  have hzero : Tendsto boundary atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall (fun T => (hboundary T).symm))
  have hmul := sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  exact (mul_left_cancel₀ Complex.I_ne_zero hmul).symm

/-- The right vertical integral minus the left is `2πr` in the `dt`
normalization. The actual Mellin application must still discharge the
two integrability and the two horizontal-limit hypotheses below. -/
theorem vertical_integral_difference_eq_residue_of_simple_pole
    {f g : ℂ → ℂ} {r : ℂ} (hg : Differentiable ℂ g)
    (heq : ∀ s : ℂ, s ≠ 1 → f s = g s + r / (s - 1))
    {a b : ℝ} (ha : a < 1) (hb : 1 < b)
    (hinta : Integrable (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * Complex.I)))
    (hintb : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hht : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0))
    (hhb : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) = 2 * (Real.pi : ℂ) * r := by
  have hv (σ : ℝ) (hσ : σ ≠ 1) (T : ℝ) :
      (∫ t : ℝ in -T..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in -T..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ in -T..T, r / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
    apply simple_pole_regular_part_intervalIntegral hg.continuous heq
      (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
    intro t h
    apply hσ
    simpa using congrArg Complex.re h
  have hh (t : ℝ) (ht : t ≠ 0) :
      (∫ σ : ℝ in a..b, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ σ : ℝ in a..b, f ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ σ : ℝ in a..b, r / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
    apply simple_pole_regular_part_intervalIntegral hg.continuous heq
      (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
    intro σ h
    apply ht
    simpa using congrArg Complex.im h
  have hla := intervalIntegral_tendsto_integral hinta tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hintb tendsto_neg_atTop_atBot tendsto_id
  have hgla : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      g ((a : ℂ) + (t : ℂ) * Complex.I)) atTop
      (𝓝 ((∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) -
        (-(r * (Real.pi : ℂ))))) :=
    (hla.sub (vertical_simple_pole_tendsto_left ha r)).congr'
      (Eventually.of_forall (fun T => (hv a ha.ne T).symm))
  have hglb : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      g ((b : ℂ) + (t : ℂ) * Complex.I)) atTop
      (𝓝 ((∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
        r * (Real.pi : ℂ))) :=
    (hlb.sub (vertical_simple_pole_tendsto_right hb r)).congr'
      (Eventually.of_forall (fun T => (hv b hb.ne' T).symm))
  have hght : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      g ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hlim := hht.sub (horizontal_simple_pole_tendsto_zero a b r)
    simp only [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hh T hT.ne').symm
  have hghb : Tendsto (fun T : ℝ => ∫ σ : ℝ in a..b,
      g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hlim := hhb.sub (horizontal_simple_pole_neg_tendsto_zero a b r)
    simp only [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hh (-T) (neg_ne_zero.mpr hT.ne')).symm
  have hlimits := entire_vertical_symmetric_limits_eq hg a b hgla hglb hght hghb
  linear_combination -hlimits

#print axioms horizontal_simple_pole_norm_le
#print axioms horizontal_simple_pole_integral_norm_le
#print axioms horizontal_simple_pole_tendsto_zero
#print axioms horizontal_simple_pole_neg_tendsto_zero
#print axioms simple_pole_regular_part_intervalIntegral
#print axioms entire_vertical_symmetric_limits_eq
#print axioms vertical_integral_difference_eq_residue_of_simple_pole

end EllipticFirstMoment
