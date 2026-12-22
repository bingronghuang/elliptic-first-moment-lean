import EllipticFirstMoment.YoungCubicMellinKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Uniform derivative bounds for shifting the real parts of Mellin variables

A globally smooth positive coordinate agrees with x on x >= delta. It
lets us extend the real-power multiplier smoothly across the axes without
changing a supported amplitude. Compactness in the exponent parameters
and normalized spatial coordinates bounds all required multiplier
derivatives before the original amplitude is chosen. The iterated Leibniz
bound then gives a common constant times the original derivative bound.

No Mellin-kernel or contour-shift estimate is an input to this module.
This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open Set
open scoped ContDiff

noncomputable def positiveCoordinate (δ x : ℝ) : ℝ :=
  δ * (1 - Real.smoothTransition (2 * x / δ - 1)) +
    x * Real.smoothTransition (2 * x / δ - 1)

theorem positiveCoordinate_contDiff (δ : ℝ) :
    ContDiff ℝ ∞ (positiveCoordinate δ) := by
  have ht : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2 * x / δ - 1)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  exact (contDiff_const.mul (contDiff_const.sub ht)).add (contDiff_id.mul ht)

theorem positiveCoordinate_eq {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    positiveCoordinate δ x = x := by
  have ht : 1 ≤ 2 * x / δ - 1 := by
    have h : 2 ≤ 2 * x / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  simp [positiveCoordinate, Real.smoothTransition.one_of_one_le ht]

theorem positiveCoordinate_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < positiveCoordinate δ x := by
  by_cases hx : x ≤ δ / 2
  · have ht : 2 * x / δ - 1 ≤ 0 := by
      have h : 2 * x / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
      linarith
    simpa [positiveCoordinate, Real.smoothTransition.zero_of_nonpos ht] using hδ
  · have hxpos : 0 < x := by linarith
    by_cases ht : Real.smoothTransition (2 * x / δ - 1) = 1
    · simpa [positiveCoordinate, ht] using hxpos
    · have htlt : Real.smoothTransition (2 * x / δ - 1) < 1 :=
        lt_of_le_of_ne (Real.smoothTransition.le_one _) ht
      exact add_pos_of_pos_of_nonneg (mul_pos hδ (sub_pos.mpr htlt))
        (mul_nonneg hxpos.le (Real.smoothTransition.nonneg _))

noncomputable def smoothMellinWeight (δ : ℝ) (p z : ℝ × ℝ) : ℂ :=
  Complex.exp (↑(Real.log (positiveCoordinate δ z.1)) * (p.1 : ℂ) +
    ↑(Real.log (positiveCoordinate δ z.2)) * (p.2 : ℂ))

theorem smoothMellinWeight_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => smoothMellinWeight δ w.1 w.2) := by
  have hlog : ContDiff ℝ ∞ (fun x : ℝ => Real.log (positiveCoordinate δ x)) :=
    (positiveCoordinate_contDiff δ).log (fun x => (positiveCoordinate_pos hδ x).ne')
  have h₁ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (Real.log (positiveCoordinate δ w.2.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hlog.comp (contDiff_fst.comp contDiff_snd))
  have h₂ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (Real.log (positiveCoordinate δ w.2.2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hlog.comp (contDiff_snd.comp contDiff_snd))
  have hp₁ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.1.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hp₂ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.1.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  exact ((h₁.mul hp₁).add (h₂.mul hp₂)).cexp

/-- Restricting a full derivative to the spatial directions cannot
increase its operator norm. The parameter itself is held fixed. -/
theorem norm_iteratedFDeriv_slice_le
    (G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (hG : ContDiff ℝ ∞ G)
    (p z : ℝ × ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => G (p, x)) z‖ ≤
      ‖iteratedFDeriv ℝ n G (p, z)‖ := by
  let j := LinearIsometry.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hshift : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G ((p, 0) + w)) :=
    hG.comp (contDiff_const.add contDiff_id)
  have he := j.toContinuousLinearMap.iteratedFDeriv_comp_right hshift z
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hb := (iteratedFDeriv ℝ n
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G ((p, 0) + w)) (j z)).norm_compContinuous_linearIsometry_le
      (fun _ : Fin n => j)
  have hle : ‖iteratedFDeriv ℝ n
      ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => G ((p, 0) + w)) ∘
        j.toContinuousLinearMap) z‖ ≤
      ‖iteratedFDeriv ℝ n
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G ((p, 0) + w)) (j z)‖ := by
    rw [he]
    exact hb
  simpa only [j, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
    iteratedFDeriv_comp_add_left] using hle

/-- This multiplier bound is chosen before F and its derivative bound M.
The real exponents range over one fixed compact rectangle. -/
theorem smoothMellinWeight_uniform_derivatives {δ : ℝ} (hδ : 0 < δ)
    (a₀ a₁ b₀ b₁ X₀ X₁ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (Icc a₀ a₁) ×ˢ (Icc b₀ b₁),
      ∀ z ∈ (Icc X₀ X₁) ×ˢ (Icc X₀ X₁), ∀ n : ℕ, n ≤ N →
        ‖iteratedFDeriv ℝ n (smoothMellinWeight δ p) z‖ ≤ C := by
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ :=
    fun w => smoothMellinWeight δ w.1 w.2
  have hG : ContDiff ℝ ∞ G := smoothMellinWeight_contDiff hδ
  have hcompact : IsCompact
      (((Icc a₀ a₁) ×ˢ (Icc b₀ b₁)) ×ˢ ((Icc X₀ X₁) ×ˢ (Icc X₀ X₁))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hbound (n : ℕ) : ∃ C : ℝ, ∀ w ∈
      ((Icc a₀ a₁) ×ˢ (Icc b₀ b₁)) ×ˢ ((Icc X₀ X₁) ×ˢ (Icc X₀ X₁)),
      ‖iteratedFDeriv ℝ n G w‖ ≤ C :=
    hcompact.exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (show (n : ℕ∞ω) ≤ ∞ by simp)).continuousOn
  choose A hA using hbound
  let C : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), |A i|
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p hp z hz n hn
  have hAn : A n ≤ C := by
    have hs : |A n| ≤ ∑ i ∈ Finset.range (N + 1), |A i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (A i))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    dsimp [C]
    linarith [le_abs_self (A n)]
  exact (norm_iteratedFDeriv_slice_le G hG p z n).trans
    ((hA n (p, z) ⟨hp, hz⟩).trans hAn)

theorem mellinReweightedAmplitude_eq_smoothWeight {F : ℝ × ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hF : SupportedInPositiveBox L F) (a b : ℝ) :
    mellinReweightedAmplitude F (a : ℂ) (b : ℂ) =
      fun z => smoothMellinWeight L⁻¹ (a, b) z * F z := by
  funext z
  by_cases hz : F z = 0
  · simp [mellinReweightedAmplitude, hz]
  · have hb := hF hz
    simp only [mellinReweightedAmplitude, smoothMellinWeight,
      positiveCoordinate_eq (inv_pos.mpr hL) hb.1.1,
      positiveCoordinate_eq (inv_pos.mpr hL) hb.2.1]

/-- A single constant controls every derivative needed by the pure kernel
input, uniformly over a fixed compact interval of both real parts. -/
theorem mellinReweightedAmplitude_uniform_derivatives {L : ℝ} (hL : 0 < L)
    (a₀ a₁ b₀ b₁ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ F → SupportedInPositiveBox L F → ∀ M : ℝ, 0 ≤ M →
      (∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (mellinReweightedAmplitude F (a : ℂ) (b : ℂ)) z‖ ≤ C * M := by
  obtain ⟨Cw, hCw, hweight⟩ := smoothMellinWeight_uniform_derivatives
    (inv_pos.mpr hL) a₀ a₁ b₀ b₁ L⁻¹ L N
  refine ⟨(2 : ℝ) ^ N * Cw, by positivity, ?_⟩
  intro F hF hsupport M hM hderiv a ha b hb n hn z
  by_cases hz : z ∈ (Icc L⁻¹ L) ×ˢ (Icc L⁻¹ L)
  · rw [mellinReweightedAmplitude_eq_smoothWeight hL hsupport]
    have hj : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((a, b), x)) :=
      contDiff_const.prodMk contDiff_id
    have hw : ContDiff ℝ ∞ (smoothMellinWeight L⁻¹ (a, b)) := by
      have hc := (smoothMellinWeight_contDiff (inv_pos.mpr hL)).comp hj
      simpa only [Function.comp_def] using hc
    have hprod := norm_iteratedFDeriv_mul_le hw hF z (show (n : ℕ∞ω) ≤ ∞ by simp)
    have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (smoothMellinWeight L⁻¹ (a, b)) z‖ *
          ‖iteratedFDeriv ℝ (n - i) F z‖ := hprod
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cw * M := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hweight (a, b) ⟨ha, hb⟩ z hz i (hin.trans hn))
            (Nat.cast_nonneg _))
          (hderiv (n - i) ((Nat.sub_le _ _).trans hn) z)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hCw.le)
      _ = (2 : ℝ) ^ n * Cw * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]
      _ ≤ ((2 : ℝ) ^ N * Cw) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hCw.le) hM
  · have hsupport' := mellinReweightedAmplitude_supported hsupport (a : ℂ) (b : ℂ)
    have hts : tsupport (mellinReweightedAmplitude F (a : ℂ) (b : ℂ)) ⊆
        (Icc L⁻¹ L) ×ˢ (Icc L⁻¹ L) :=
      closure_minimal hsupport' (isClosed_Icc.prod isClosed_Icc)
    have hzero : iteratedFDeriv ℝ n
        (mellinReweightedAmplitude F (a : ℂ) (b : ℂ)) z = 0 := by
      by_contra hne
      exact hz (hts ((support_iteratedFDeriv_subset n) hne))
    rw [hzero, norm_zero]
    positivity

#print axioms positiveCoordinate_contDiff
#print axioms positiveCoordinate_eq
#print axioms positiveCoordinate_pos
#print axioms smoothMellinWeight_contDiff
#print axioms norm_iteratedFDeriv_slice_le
#print axioms smoothMellinWeight_uniform_derivatives
#print axioms mellinReweightedAmplitude_eq_smoothWeight
#print axioms mellinReweightedAmplitude_uniform_derivatives

end EllipticFirstMoment
