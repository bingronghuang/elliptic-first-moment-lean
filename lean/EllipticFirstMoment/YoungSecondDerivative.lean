import EllipticFirstMoment.YoungFirstDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# Threshold decomposition for the second-derivative estimate

The two cut points are obtained by the intermediate value theorem for the
actual phase derivative. The middle interval length follows from the mean
value inequality. The outer intervals use the proved first-derivative bound.
No van der Corput bound or partition identity is an input.

This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungVanDerCorput

open MeasureTheory Set
open scoped Interval ComplexConjugate

/-- The actual two threshold points, including clipped endpoint cases. -/
theorem monotone_threshold_partition {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (D : ℝ → ℝ) (hD : ContinuousOn D (Icc a b)) (hmono : MonotoneOn D (Icc a b))
    (ha : D a ≤ μ) (hb : -μ ≤ D b) :
    ∃ c d : ℝ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ -μ ≤ D c ∧ D d ≤ μ ∧
      (c = a ∨ D c = -μ) ∧ (d = b ∨ D d = μ) := by
  have hleft : ∃ c ∈ Icc a b, -μ ≤ D c ∧ (c = a ∨ D c = -μ) := by
    by_cases h : -μ ≤ D a
    · exact ⟨a, ⟨le_rfl, hab⟩, h, Or.inl rfl⟩
    · obtain ⟨c, hc, heq⟩ := intermediate_value_Icc hab hD
        (show -μ ∈ Icc (D a) (D b) from ⟨(lt_of_not_ge h).le, hb⟩)
      exact ⟨c, hc, by rw [heq], Or.inr heq⟩
  have hright : ∃ d ∈ Icc a b, D d ≤ μ ∧ (d = b ∨ D d = μ) := by
    by_cases h : D b ≤ μ
    · exact ⟨b, ⟨hab, le_rfl⟩, h, Or.inl rfl⟩
    · obtain ⟨d, hd, heq⟩ := intermediate_value_Icc hab hD
        (show μ ∈ Icc (D a) (D b) from ⟨ha, (lt_of_not_ge h).le⟩)
      exact ⟨d, hd, by rw [heq], Or.inr heq⟩
  obtain ⟨c, hc, hcge, hcend⟩ := hleft
  obtain ⟨d, hd, hdle, hdend⟩ := hright
  have hcd : c ≤ d := by
    rcases hcend with hca | hcv
    · simpa only [hca] using hd.1
    · rcases hdend with hdb | hdv
      · simpa only [hdb] using hc.2
      · by_contra h
        have hm := hmono hd hc (le_of_lt (lt_of_not_ge h))
        rw [hcv, hdv] at hm
        linarith
  exact ⟨c, d, hc.1, hcd, hd.2, hcge, hdle, hcend, hdend⟩

private theorem subinterval_subset {a b u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) : uIcc u v ⊆ Icc a b := by
  intro x hx
  rw [uIcc_of_le huv] at hx
  exact ⟨hau.trans hx.1, hx.2.trans hvb⟩

/-- The threshold estimate for a positive second derivative, before choosing μ. -/
theorem second_derivative_pos_threshold_bound {a b lam μ : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hμ : 0 < μ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsecond : ∀ x ∈ Icc a b, lam ≤ deriv (deriv φ) x) :
    ‖∫ x in a..b, oscillator φ x‖ ≤ 2 * μ / lam + 6 / μ := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hD : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hDd : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hmono : MonotoneOn (deriv φ) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hD.continuousOn hDd.differentiableOn
      (fun x hx => hlam.le.trans (hsecond x (interior_subset hx)))
  have hfirst (u v : ℝ) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
      (hsign : (∀ x ∈ uIcc u v, μ ≤ deriv φ x) ∨
        (∀ x ∈ uIcc u v, deriv φ x ≤ -μ)) :
      ‖∫ x in u..v, oscillator φ x‖ ≤ 3 / μ :=
    first_derivative_norm_le_of_contDiff huv hμ φ hφ hsign
      (Or.inl (fun x hx => hlam.le.trans
        (hsecond x (subinterval_subset hau huv hvb hx))))
  have hroom : 3 / μ ≤ 2 * μ / lam + 6 / μ := by
    have h₁ : 0 ≤ 2 * μ / lam := by positivity
    have h₂ : (3 : ℝ) / μ ≤ 6 / μ :=
      div_le_div_of_nonneg_right (by norm_num) hμ.le
    exact h₂.trans (le_add_of_nonneg_left h₁)
  by_cases hleft : μ < deriv φ a
  · apply (hfirst a b le_rfl hab le_rfl (Or.inl ?_)).trans hroom
    intro x hx
    have hx' := subinterval_subset le_rfl hab le_rfl hx
    exact hleft.le.trans (hmono ⟨le_rfl, hab⟩ hx' hx'.1)
  by_cases hright : deriv φ b < -μ
  · apply (hfirst a b le_rfl hab le_rfl (Or.inr ?_)).trans hroom
    intro x hx
    have hx' := subinterval_subset le_rfl hab le_rfl hx
    exact (hmono hx' ⟨hab, le_rfl⟩ hx'.2).trans hright.le
  obtain ⟨c, d, hac, hcd, hdb, hDc, hDd', hcend, hdend⟩ :=
    monotone_threshold_partition hab hμ (deriv φ) hD.continuousOn hmono
      (le_of_not_gt hleft) (le_of_not_gt hright)
  have hcb : c ≤ b := hcd.trans hdb
  have had : a ≤ d := hac.trans hcd
  have hcl : c ∈ Icc a b := ⟨hac, hcb⟩
  have hdr : d ∈ Icc a b := ⟨had, hdb⟩
  have hgap : lam * (d - c) ≤ deriv φ d - deriv φ c :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hD.continuousOn
      hDd.differentiableOn (fun x hx => hsecond x (interior_subset hx)) c hcl d hdr hcd
  have hlength : d - c ≤ 2 * μ / lam := by
    apply (le_div_iff₀ hlam).mpr
    nlinarith
  have hcenter : ‖∫ x in c..d, oscillator φ x‖ ≤ 2 * μ / lam := by
    have hbound : ‖∫ x in c..d, oscillator φ x‖ ≤ d - c := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := c) (b := d) (C := (1 : ℝ))
        (fun x _ => (oscillator_norm φ x).le)
      simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hcd)] using h
    exact hbound.trans hlength
  have hleftBound : ‖∫ x in a..c, oscillator φ x‖ ≤ 3 / μ := by
    rcases hcend with hca | hDc'
    · rw [hca, intervalIntegral.integral_same, norm_zero]
      positivity
    · apply hfirst a c le_rfl hac hcb (Or.inr ?_)
      intro x hx
      have hx' := subinterval_subset le_rfl hac hcb hx
      have hxc : x ≤ c :=
        (show x ∈ Icc a c from by simpa only [uIcc_of_le hac] using hx).2
      exact (hmono hx' hcl hxc).trans_eq hDc'
  have hrightBound : ‖∫ x in d..b, oscillator φ x‖ ≤ 3 / μ := by
    rcases hdend with hdb' | hDd''
    · rw [hdb', intervalIntegral.integral_same, norm_zero]
      positivity
    · apply hfirst d b had hdb le_rfl (Or.inl ?_)
      intro x hx
      have hx' := subinterval_subset had hdb le_rfl hx
      have hdx : d ≤ x :=
        (show x ∈ Icc d b from by simpa only [uIcc_of_le hdb] using hx).1
      simpa only [hDd''] using hmono hdr hx' hdx
  have hEc : Continuous (oscillator φ) :=
    continuous_iff_continuousAt.mpr
      (fun x => (oscillator_hasDerivAt (hφd x).hasDerivAt).continuousAt)
  have hsplit : (∫ x in a..b, oscillator φ x) =
      (∫ x in a..c, oscillator φ x) + (∫ x in c..d, oscillator φ x) +
        ∫ x in d..b, oscillator φ x := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hEc.intervalIntegrable a c) (hEc.intervalIntegrable c d),
      intervalIntegral.integral_add_adjacent_intervals
      (hEc.intervalIntegrable a d) (hEc.intervalIntegrable d b)]
  rw [hsplit]
  calc
    _ ≤ ‖(∫ x in a..c, oscillator φ x) + (∫ x in c..d, oscillator φ x)‖ +
        ‖∫ x in d..b, oscillator φ x‖ := norm_add_le _ _
    _ ≤ ‖∫ x in a..c, oscillator φ x‖ + ‖∫ x in c..d, oscillator φ x‖ +
        ‖∫ x in d..b, oscillator φ x‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 3 / μ + 2 * μ / lam + 3 / μ :=
      add_le_add (add_le_add hleftBound hcenter) hrightBound
    _ = _ := by ring

/-- The positive second-derivative estimate, with the explicit constant eight. -/
theorem second_derivative_pos_norm_le {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsecond : ∀ x ∈ Icc a b, lam ≤ deriv (deriv φ) x) :
    ‖∫ x in a..b, oscillator φ x‖ ≤ 8 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h := second_derivative_pos_threshold_bound hab hlam hs φ hφ hsecond
  have heq : 2 * Real.sqrt lam / lam + 6 / Real.sqrt lam = 8 / Real.sqrt lam := by
    field_simp [hlam.ne', hs.ne']
    nlinarith [Real.sq_sqrt hlam.le]
  simpa only [heq] using h

/-- A continuous real function separated from zero has a fixed sign on the interval. -/
theorem continuous_abs_gap_sign {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hgap : ∀ x ∈ Icc a b, lam ≤ |f x|) :
    (∀ x ∈ Icc a b, lam ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ -lam) := by
  have ha := hgap a ⟨le_rfl, hab⟩
  by_cases hfa : 0 ≤ f a
  · rw [abs_of_nonneg hfa] at ha
    left
    intro x hx
    by_cases hfx : 0 ≤ f x
    · simpa only [abs_of_nonneg hfx] using hgap x hx
    · have hcont : ContinuousOn f (Icc a x) :=
        hf.mono (Icc_subset_Icc le_rfl hx.2)
      obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc' hx.1 hcont
        (show (0 : ℝ) ∈ Icc (f x) (f a) from ⟨(lt_of_not_ge hfx).le, hfa⟩)
      have hzgap := hgap z ⟨hz.1, hz.2.trans hx.2⟩
      rw [hzero, abs_zero] at hzgap
      linarith
  · have hfa' : f a ≤ 0 := (lt_of_not_ge hfa).le
    rw [abs_of_nonpos hfa'] at ha
    right
    intro x hx
    by_cases hfx : f x ≤ 0
    · have h := hgap x hx
      rw [abs_of_nonpos hfx] at h
      linarith
    · have hcont : ContinuousOn f (Icc a x) :=
        hf.mono (Icc_subset_Icc le_rfl hx.2)
      obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hx.1 hcont
        (show (0 : ℝ) ∈ Icc (f a) (f x) from ⟨hfa', (lt_of_not_ge hfx).le⟩)
      have hzgap := hgap z ⟨hz.1, hz.2.trans hx.2⟩
      rw [hzero, abs_zero] at hzgap
      linarith

theorem oscillator_neg (φ : ℝ → ℝ) (x : ℝ) :
    oscillator (fun y => -φ y) x = conj (oscillator φ x) := by
  rw [oscillator, oscillator, ← Complex.exp_conj]
  congr 1
  simp

theorem norm_integral_oscillator_neg (φ : ℝ → ℝ) (a b : ℝ) :
    ‖∫ x in a..b, oscillator (fun y => -φ y) x‖ =
      ‖∫ x in a..b, oscillator φ x‖ := by
  simp_rw [oscillator_neg]
  rw [intervalIntegral.intervalIntegral_conj, RCLike.norm_conj]

/-- The bare second-derivative van der Corput bound for either sign. -/
theorem second_derivative_norm_le {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsecond : ∀ x ∈ Icc a b, lam ≤ |deriv (deriv φ) x|) :
    ‖∫ x in a..b, oscillator φ x‖ ≤ 8 / Real.sqrt lam := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  rcases continuous_abs_gap_sign hab hlam (deriv (deriv φ))
      hφ₁.continuous_deriv_one.continuousOn hsecond with hpos | hneg
  · exact second_derivative_pos_norm_le hab hlam φ hφ hpos
  · have hnegsecond : ∀ x ∈ Icc a b,
        lam ≤ deriv (deriv (fun y => -φ y)) x := by
      intro x hx
      simp only [deriv.fun_neg', deriv.fun_neg]
      linarith [hneg x hx]
    have h := second_derivative_pos_norm_le hab hlam (fun y => -φ y) hφ.neg hnegsecond
    rw [norm_integral_oscillator_neg] at h
    exact h

#print axioms monotone_threshold_partition
#print axioms second_derivative_pos_threshold_bound
#print axioms second_derivative_pos_norm_le
#print axioms continuous_abs_gap_sign
#print axioms oscillator_neg
#print axioms norm_integral_oscillator_neg
#print axioms second_derivative_norm_le

end EllipticFirstMoment.YoungVanDerCorput
