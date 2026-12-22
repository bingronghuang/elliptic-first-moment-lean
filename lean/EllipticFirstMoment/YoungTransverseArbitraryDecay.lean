import EllipticFirstMoment.YoungTransverseIBP
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

/-!
# Arbitrary prescribed decay in the transverse frequency

For the actual oscillator exp(i tau x), J integrations by parts give the
exact factor (-i tau)^J. A bound for the zeroth and J-th derivatives then
gives decay (1+|tau|)^(-J), including zero frequency. Only C^J regularity and
finitely many derivative bounds are used. Compact support in [a,b] supplies
every endpoint condition after enlarging the integration interval by one.

This module proves a one-dimensional transverse estimate. It does not
assert arbitrary-order nonstationary decay for the nonlinear longitudinal
phase or identify derivatives of the actual two-dimensional Mellin amplitude.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungTransverse

open Complex MeasureTheory Set
open scoped Interval ContDiff

/-- The actual iterated derivatives have no support outside the original
topological support. No differentiability assumption is needed here. -/
theorem iteratedDeriv_tsupport_subset (J : ℕ) (f : ℝ → ℂ) :
    tsupport (iteratedDeriv J f) ⊆ tsupport f := by
  induction J with
  | zero => simp only [iteratedDeriv_zero]; exact Subset.rfl
  | succ J ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem iteratedDeriv_eq_zero_off_tsupport (J : ℕ) (f : ℝ → ℂ) {x : ℝ}
    (hx : x ∉ tsupport f) : iteratedDeriv J f x = 0 := by
  by_contra hn
  exact hx (iteratedDeriv_tsupport_subset J f (subset_tsupport _ hn))

/-- J exact integrations by parts, without division by the frequency.
The endpoint conditions concern only the actual derivatives of orders < J. -/
theorem integral_iteratedDeriv {a b τ : ℝ} (J : ℕ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ J f)
    (ha : ∀ j : ℕ, j < J → iteratedDeriv j f a = 0)
    (hb : ∀ j : ℕ, j < J → iteratedDeriv j f b = 0) :
    (∫ x in a..b, oscillator τ x * iteratedDeriv J f x) =
      (-((τ : ℂ) * Complex.I)) ^ J *
        (∫ x in a..b, oscillator τ x * f x) := by
  revert hf ha hb
  induction J with
  | zero =>
    intro hf ha hb
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ J ih =>
    intro hf ha hb
    have hreg := contDiff_nat_iff_iteratedDeriv.mp hf
    have hfJ : ContDiff ℝ J f := contDiff_nat_iff_iteratedDeriv.mpr
      ⟨fun j hj => hreg.1 j (hj.trans (Nat.le_succ J)),
        fun j hj => hreg.2 j (hj.trans (Nat.lt_succ_self J))⟩
    have hstep : (∫ x in a..b, oscillator τ x * iteratedDeriv (J + 1) f x) =
        -((τ : ℂ) * Complex.I) *
          (∫ x in a..b, oscillator τ x * iteratedDeriv J f x) := by
      apply integral_derivative
      · intro x _
        simpa only [iteratedDeriv_succ] using!
          (hreg.2 J (Nat.lt_succ_self J) x).hasDerivAt
      · exact (hreg.1 (J + 1) le_rfl).continuousOn
      · exact ha J (Nat.lt_succ_self J)
      · exact hb J (Nat.lt_succ_self J)
    rw [hstep, ih hfJ (fun j hj => ha j (hj.trans (Nat.lt_succ_self J)))
      (fun j hj => hb j (hj.trans (Nat.lt_succ_self J))), pow_succ]
    ring

/-- A bounded J-th derivative controls the frequency-weighted norm of the
actual integral. This identity-based form still includes tau = 0. -/
theorem abs_frequency_pow_mul_norm_integral_le {a b τ M : ℝ}
    (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ J f)
    (ha : ∀ j : ℕ, j < J → iteratedDeriv j f a = 0)
    (hb : ∀ j : ℕ, j < J → iteratedDeriv j f b = 0)
    (hJ : ∀ x ∈ uIcc a b, ‖iteratedDeriv J f x‖ ≤ M) :
    |τ| ^ J * ‖∫ x in a..b, oscillator τ x * f x‖ ≤ M * |b - a| := by
  have heq := congrArg norm (integral_iteratedDeriv J f hf ha hb (τ := τ))
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at heq
  rw [← heq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_mul, oscillator_norm, one_mul]
  exact hJ x ⟨hx.1.le, hx.2⟩

/-- Arbitrary natural-order transverse decay from the zeroth and J-th
derivative bounds. The explicit constant is 2^J times the interval length. -/
theorem norm_integral_le_one_add_abs_pow {a b τ M : ℝ}
    (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ J f)
    (ha : ∀ j : ℕ, j < J → iteratedDeriv j f a = 0)
    (hb : ∀ j : ℕ, j < J → iteratedDeriv j f b = 0)
    (h₀ : ∀ x ∈ uIcc a b, ‖f x‖ ≤ M)
    (hJ : ∀ x ∈ uIcc a b, ‖iteratedDeriv J f x‖ ≤ M) :
    ‖∫ x in a..b, oscillator τ x * f x‖ ≤
      (2 : ℝ) ^ J * M * |b - a| / (1 + |τ|) ^ J := by
  have hbase : ‖∫ x in a..b, oscillator τ x * f x‖ ≤ M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, oscillator_norm, one_mul]
    exact h₀ x ⟨hx.1.le, hx.2⟩
  have hweighted := abs_frequency_pow_mul_norm_integral_le J f hf ha hb hJ (τ := τ)
  have hnonneg := norm_nonneg (∫ x in a..b, oscillator τ x * f x)
  apply (le_div_iff₀ (by positivity : 0 < (1 + |τ|) ^ J)).mpr
  by_cases hsmall : |τ| ≤ 1
  · have hp : (1 + |τ|) ^ J ≤ (2 : ℝ) ^ J :=
      pow_le_pow_left₀ (by positivity) (by linarith) J
    calc
      _ ≤ ‖∫ x in a..b, oscillator τ x * f x‖ * (2 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_left hp hnonneg
      _ ≤ (M * |b - a|) * (2 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = _ := by ring
  · have hlarge : 1 ≤ |τ| := le_of_lt (lt_of_not_ge hsmall)
    have hp : (1 + |τ|) ^ J ≤ (2 : ℝ) ^ J * |τ| ^ J := by
      calc
        _ ≤ (2 * |τ|) ^ J := pow_le_pow_left₀ (by positivity) (by linarith) J
        _ = _ := mul_pow _ _ _
    calc
      _ ≤ ‖∫ x in a..b, oscillator τ x * f x‖ * ((2 : ℝ) ^ J * |τ| ^ J) :=
        mul_le_mul_of_nonneg_left hp hnonneg
      _ = (2 : ℝ) ^ J * (|τ| ^ J * ‖∫ x in a..b, oscillator τ x * f x‖) := by ring
      _ ≤ (2 : ℝ) ^ J * (M * |b - a|) :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = _ := by ring

/-- Compact support and continuity make the full oscillatory integral
integrable; the later bound is not using Bochner's value on nonintegrable data. -/
theorem oscillator_mul_integrable_of_support {a b τ : ℝ} (f : ℝ → ℂ)
    (hf : Continuous f) (hsupport : Function.support f ⊆ Icc a b) :
    Integrable (fun x : ℝ => oscillator τ x * f x) := by
  have hs : Function.support (fun x : ℝ => oscillator τ x * f x) ⊆ Icc a b := by
    intro x hx
    apply hsupport
    intro hz
    exact hx (by
      change oscillator τ x * f x = 0
      rw [hz, mul_zero])
  have hc : HasCompactSupport (fun x : ℝ => oscillator τ x * f x) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hs isClosed_Icc)
  exact ((oscillator_continuous τ).mul hf).integrable_of_hasCompactSupport hc

/-- A fixed closed support interval automatically provides every endpoint
condition on the enlarged interval. The conclusion is the full real integral,
and its constant depends only on J,a,b and the finite derivative bound M. -/
theorem norm_integral_le_of_compact_interval {a b τ M : ℝ}
    (hab : a ≤ b) (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ J f)
    (hsupport : Function.support f ⊆ Icc a b)
    (hbound : ∀ j : ℕ, j ≤ J → ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ M) :
    ‖∫ x : ℝ, oscillator τ x * f x‖ ≤
      (2 : ℝ) ^ J * M * (b - a + 2) / (1 + |τ|) ^ J := by
  have hts : tsupport f ⊆ Icc a b := closure_minimal hsupport isClosed_Icc
  have ha : a - 1 ∉ tsupport f := by
    intro hx
    have := (hts hx).1
    linarith
  have hb : b + 1 ∉ tsupport f := by
    intro hx
    have := (hts hx).2
    linarith
  have hproduct : Function.support (fun x : ℝ => oscillator τ x * f x) ⊆
      Ioc (a - 1) (b + 1) := by
    intro x hx
    have hfx : f x ≠ 0 := by
      intro hz
      exact hx (by
        change oscillator τ x * f x = 0
        rw [hz, mul_zero])
    have hx' := hsupport hfx
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hproduct]
  have hdecay := norm_integral_le_one_add_abs_pow (a := a - 1) (b := b + 1)
    (τ := τ) J f hf
    (fun j _ => iteratedDeriv_eq_zero_off_tsupport j f ha)
    (fun j _ => iteratedDeriv_eq_zero_off_tsupport j f hb)
    (fun x _ => by simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le J) x)
    (fun x _ => hbound J le_rfl x)
  have hlength : |(b + 1) - (a - 1)| = b - a + 2 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  simpa only [hlength] using hdecay

/-- The same actual integral bound in terms of the Fréchet operator norms
through order J, matching the finite seminorm convention of the Mellin kernel. -/
theorem norm_integral_le_of_compact_interval_fderiv {a b τ M : ℝ}
    (hab : a ≤ b) (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ J f)
    (hsupport : Function.support f ⊆ Icc a b)
    (hbound : ∀ j : ℕ, j ≤ J → ∀ x : ℝ, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ‖∫ x : ℝ, oscillator τ x * f x‖ ≤
      (2 : ℝ) ^ J * M * (b - a + 2) / (1 + |τ|) ^ J := by
  apply norm_integral_le_of_compact_interval hab J f hf hsupport
  intro j hj x
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound j hj x

/-- The constant is selected before the amplitude, its finite seminorm bound
and the transverse frequency. No decay estimate is among the assumptions. -/
theorem exists_arbitrary_transverse_decay_constant (J : ℕ) (a b : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ J f →
      Function.support f ⊆ Icc a b → ∀ M : ℝ,
      (∀ j : ℕ, j ≤ J → ∀ x : ℝ, ‖iteratedFDeriv ℝ j f x‖ ≤ M) →
      ∀ τ : ℝ, ‖∫ x : ℝ, oscillator τ x * f x‖ ≤ C * M / (1 + |τ|) ^ J := by
  refine ⟨(2 : ℝ) ^ J * (b - a + 2), mul_pos (by positivity) (by linarith), ?_⟩
  intro f hf hsupport M hbound τ
  have h := norm_integral_le_of_compact_interval_fderiv hab J f hf hsupport hbound
    (τ := τ)
  convert h using 1 <;> ring

#print axioms iteratedDeriv_tsupport_subset
#print axioms iteratedDeriv_eq_zero_off_tsupport
#print axioms integral_iteratedDeriv
#print axioms abs_frequency_pow_mul_norm_integral_le
#print axioms norm_integral_le_one_add_abs_pow
#print axioms oscillator_mul_integrable_of_support
#print axioms norm_integral_le_of_compact_interval
#print axioms norm_integral_le_of_compact_interval_fderiv
#print axioms exists_arbitrary_transverse_decay_constant

end EllipticFirstMoment.YoungTransverse
