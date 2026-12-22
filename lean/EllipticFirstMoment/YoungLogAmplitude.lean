import EllipticFirstMoment.YoungCubicMellinKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# The actual amplitude after the logarithmic shear

The coordinate map is (a,b) -> (exp(a+b/3),exp(b)), and the multiplier is
exp(a/2+2b/3). These are exactly the amplitude factors in the central-line
change of variables; no integral transformation is asserted in this file.

A normalized amplitude supported in [1/L,L]^2 gives a transformed amplitude
supported in [-4 log L/3,4 log L/3] x [-log L,log L]. Compactness bounds the
derivatives of the two fixed geometric maps on this fixed box. The quantitative
chain rule and Leibniz bound then give a constant chosen before F and M.
Only derivatives of F through the requested order N are used. In particular,
N=4 is sufficient for this amplitude step.

All support, smoothness and derivative bounds are proved here. This source
awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungLog

open Set
open scoped ContDiff BigOperators

noncomputable def coordinateMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (z.1 + z.2 / 3), Real.exp z.2)

noncomputable def multiplier (z : ℝ × ℝ) : ℂ :=
  (Real.exp (z.1 / 2 + 2 * z.2 / 3) : ℂ)

noncomputable def amplitude (F : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  multiplier z * F (coordinateMap z)

noncomputable def supportBox (L : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) ×ˢ
    Icc (-Real.log L) (Real.log L)

theorem amplitude_apply (F : ℝ × ℝ → ℂ) (a b : ℝ) :
    amplitude F (a, b) =
      (Real.exp (a / 2 + 2 * b / 3) : ℂ) *
        F (Real.exp (a + b / 3), Real.exp b) := rfl

theorem supportBox_isCompact (L : ℝ) : IsCompact (supportBox L) :=
  isCompact_Icc.prod isCompact_Icc

theorem supportBox_isClosed (L : ℝ) : IsClosed (supportBox L) :=
  isClosed_Icc.prod isClosed_Icc

theorem coordinateMap_contDiff : ContDiff ℝ ∞ coordinateMap := by
  unfold coordinateMap
  fun_prop

theorem multiplier_contDiff : ContDiff ℝ ∞ multiplier := by
  have hreal : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => Real.exp (z.1 / 2 + 2 * z.2 / 3)) := by
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp hreal

theorem amplitude_contDiff {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (amplitude F) :=
  multiplier_contDiff.mul (hF.comp coordinateMap_contDiff)

private theorem log_bounds_of_exp_mem {L x : ℝ} (hL : 0 < L)
    (hx : Real.exp x ∈ Icc L⁻¹ L) :
    x ∈ Icc (-Real.log L) (Real.log L) := by
  constructor
  · have h := Real.log_le_log (inv_pos.mpr hL) hx.1
    simpa only [Real.log_inv, Real.log_exp] using h
  · have h := Real.log_le_log (Real.exp_pos x) hx.2
    simpa only [Real.log_exp] using h

theorem amplitude_support_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) :
    Function.support (amplitude F) ⊆ supportBox L := by
  intro z hz
  have hFz : F (coordinateMap z) ≠ 0 := by
    intro hzero
    exact hz (by simp only [amplitude, hzero, mul_zero])
  have hbox := hsupport hFz
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hx : z.1 + z.2 / 3 ∈ Icc (-Real.log L) (Real.log L) :=
    log_bounds_of_exp_mem hLpos hbox.1
  have hy : z.2 ∈ Icc (-Real.log L) (Real.log L) :=
    log_bounds_of_exp_mem hLpos hbox.2
  change z ∈ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) ×ˢ
    Icc (-Real.log L) (Real.log L)
  exact ⟨⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩, hy⟩

theorem amplitude_tsupport_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) :
    tsupport (amplitude F) ⊆ supportBox L :=
  closure_minimal (amplitude_support_subset hL hsupport) (supportBox_isClosed L)

theorem amplitude_hasCompactSupport {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) :
    HasCompactSupport (amplitude F) := by
  refine HasCompactSupport.intro (supportBox_isCompact L) ?_
  intro z hz
  by_contra h
  exact hz (amplitude_support_subset hL hsupport h)

theorem amplitude_derivative_eq_zero_off_box {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (n : ℕ)
    {z : ℝ × ℝ} (hz : z ∉ supportBox L) :
    iteratedFDeriv ℝ n (amplitude F) z = 0 := by
  by_contra h
  exact hz (amplitude_tsupport_subset hL hsupport
    (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := amplitude F) n h))

/-- Only the fixed map g enters this compactness bound. It is applied to
the geometric coordinate map and multiplier, never to the variable F. -/
private theorem fixed_derivatives_bounded (L : ℝ) (N : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → E) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ N → ∀ z ∈ supportBox L,
      ‖iteratedFDeriv ℝ i g z‖ ≤ C := by
  classical
  have hb (i : ℕ) : ∃ B : ℝ, ∀ z ∈ supportBox L,
      ‖iteratedFDeriv ℝ i g z‖ ≤ B := by
    apply (supportBox_isCompact L).exists_bound_of_continuousOn
    exact (hg.continuous_iteratedFDeriv (by simp : (i : ℕ∞ω) ≤ ∞)).continuousOn
  choose B hB using hb
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), max (B i) 0, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => le_max_right _ _))
  · intro i hi z hz
    have hsum : max (B i) 0 ≤ ∑ j ∈ Finset.range (N + 1), max (B j) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    calc
      _ ≤ B i := hB i z hz
      _ ≤ max (B i) 0 := le_max_left _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), max (B j) 0 := hsum
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem coordinateMap_derivatives_bounded (L : ℝ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ N → ∀ z ∈ supportBox L,
      ‖iteratedFDeriv ℝ i coordinateMap z‖ ≤ C :=
  fixed_derivatives_bounded L N coordinateMap coordinateMap_contDiff

theorem multiplier_derivatives_bounded (L : ℝ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ N → ∀ z ∈ supportBox L,
      ‖iteratedFDeriv ℝ i multiplier z‖ ≤ C :=
  fixed_derivatives_bounded L N multiplier multiplier_contDiff

/-- The quantitative chain rule uses only derivatives of F through N.
The constant depends on the fixed support box and N, before F and M. -/
theorem composition_derivatives_bounded (L : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ n : ℕ, n ≤ N → ∀ z ∈ supportBox L,
        ‖iteratedFDeriv ℝ n (F ∘ coordinateMap) z‖ ≤ C * M := by
  obtain ⟨G, hG, hgeometry⟩ := coordinateMap_derivatives_bounded L N
  have hGpos : 0 < G := zero_lt_one.trans_le hG
  refine ⟨(N.factorial : ℝ) * G ^ N, by positivity, ?_⟩
  intro F hF M hM hbound n hn z hz
  have hgeom (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i coordinateMap z‖ ≤ G ^ i := by
    calc
      _ ≤ G := hgeometry i (hi.trans hn) z hz
      _ ≤ G ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ hG hi1
  have hchain := norm_iteratedFDeriv_comp_le (n := n) (N := (∞ : ℕ∞ω))
    hF coordinateMap_contDiff (by simp) z (C := M) (D := G)
    (fun i hi => hbound i (hi.trans hn) (coordinateMap z)) hgeom
  have hfactorial : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hn
  have hpower : G ^ n ≤ G ^ N := pow_le_pow_right₀ hG hn
  calc
    _ ≤ (n.factorial : ℝ) * M * G ^ n := hchain
    _ ≤ (N.factorial : ℝ) * M * G ^ N :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfactorial hM) hpower
        (pow_nonneg hGpos.le n) (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = _ := by ring

/-- All derivatives through N of the actual logarithmic amplitude are
bounded globally by C(L,N) M. Outside the fixed box they vanish. -/
theorem amplitude_derivatives_bounded (L : ℝ) (hL : 1 < L) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (amplitude F) z‖ ≤ C * M := by
  obtain ⟨C, hC, hcomposition⟩ := composition_derivatives_bounded L N
  obtain ⟨W, hW, hmultiplier⟩ := multiplier_derivatives_bounded L N
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  refine ⟨(2 : ℝ) ^ N * W * C, by positivity, ?_⟩
  intro F hF hsupport M hM hbound n hn z
  by_cases hz : z ∈ supportBox L
  · have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
    have hleib := norm_iteratedFDeriv_mul_le (n := n) (N := (∞ : ℕ∞ω))
      multiplier_contDiff (hF.comp coordinateMap_contDiff) z (by simp)
    change ‖iteratedFDeriv ℝ n (amplitude F) z‖ ≤ _ at hleib
    have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i multiplier z‖ *
        ‖iteratedFDeriv ℝ (n - i) (F ∘ coordinateMap) z‖) ≤
        (2 : ℝ) ^ n * W * (C * M) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * W * (C * M) := by
          apply Finset.sum_le_sum
          intro i hi
          have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
          have hniN : n - i ≤ N := (Nat.sub_le n i).trans hn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hmultiplier i hiN z hz) (Nat.cast_nonneg _))
            (hcomposition F hF M hM hbound (n - i) hniN z hz)
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hWpos.le)
        _ = _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) =
              (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hchoose]
    calc
      _ ≤ (2 : ℝ) ^ n * W * (C * M) := hleib.trans hsum
      _ ≤ (2 : ℝ) ^ N * W * (C * M) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hWpos.le) hCM
      _ = _ := by ring
  · rw [amplitude_derivative_eq_zero_off_box hL hsupport n hz, norm_zero]
    exact mul_nonneg (by positivity) hM

/-- The fourth-order specialization used in the compact central-line
kernel proof. The constant still precedes the amplitude and its bound. -/
theorem amplitude_four_derivatives_bounded (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ i : ℕ, i ≤ 4 → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ M) →
      ∀ n : ℕ, n ≤ 4 → ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (amplitude F) z‖ ≤ C * M :=
  amplitude_derivatives_bounded L hL 4

#print axioms amplitude_apply
#print axioms supportBox_isCompact
#print axioms supportBox_isClosed
#print axioms coordinateMap_contDiff
#print axioms multiplier_contDiff
#print axioms amplitude_contDiff
#print axioms amplitude_support_subset
#print axioms amplitude_tsupport_subset
#print axioms amplitude_hasCompactSupport
#print axioms amplitude_derivative_eq_zero_off_box
#print axioms coordinateMap_derivatives_bounded
#print axioms multiplier_derivatives_bounded
#print axioms composition_derivatives_bounded
#print axioms amplitude_derivatives_bounded
#print axioms amplitude_four_derivatives_bounded

end EllipticFirstMoment.YoungLog
