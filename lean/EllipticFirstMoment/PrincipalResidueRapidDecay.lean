import EllipticFirstMoment.YoungPurePhaseDecay
import EllipticFirstMoment.YoungTransverseMixedDecay
import EllipticFirstMoment.YoungCubicCompactBound
import EllipticFirstMoment.YoungCubicMellinStrip

set_option autoImplicit false

/-!
# Joint rapid decay of the actual principal-residue Mellin kernel

At the first Mellin pole, the longitudinal frequency is zero. The actual
transverse integral supplies J2-fold frequency decay simultaneously for
all longitudinal derivatives through J1. Genuine pure-phase integration
by parts then supplies J1-fold phase decay. Only J1+J2 derivatives of the
original normalized amplitude enter the bound.

The real parts (1, sigma) are obtained by the exact reweighting identity.
Its derivative constant is uniform on the prescribed compact sigma
interval, and the external factors combine to U*V^sigma. All scales are
positive, without a lower bound of one, and both signs of q are retained.
No kernel estimate, mixed-amplitude bound, or endpoint identity is an
input to the exported bounds.

The final statement is analytic target (3) in PRINCIPAL_RESIDUE_DECAY_PLAN_031_ZH.
It does not yet insert the raw arithmetic amplitudes, sum the residue
branches, prove positivity of the main constant, or certify the final
manuscript error term. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Interval ContDiff

/-- The central-line kernel at zero first frequency. Both decay factors
come from the same actual amplitude, using exactly J1+J2 derivatives. -/
theorem youngCubicMellinKernel_pure_phase_decay_signed
    (L : ℝ) (hL : 1 < L) (J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ J₁ + J₂ → ∀ z : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 → ∀ t : ℝ,
        ‖youngCubicMellinKernel F U V q (1 / 2 : ℂ)
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * M * Real.sqrt U * Real.sqrt V /
            ((1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ * (1 + |t|) ^ J₂) := by
  let A : ℝ := YoungTransverse.horizontalRadius L
  have hA : 0 < A := YoungTransverse.horizontalRadius_pos hL
  obtain ⟨C_T, hC_T, hTransverse⟩ :=
    YoungTransverse.amplitudeIntegral_mixed_derivatives_bounded L hL J₂ J₁
  obtain ⟨C_A, hC_A, hPure⟩ := YoungPurePhase.exists_arbitrary_pure_phase_bound A hA J₁
  refine ⟨C_A * C_T, mul_pos hC_A hC_T, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q _hq t
  let α : ℝ := 2 * Real.pi * U ^ 3 / (V * (q : ℝ))
  let f : ℝ → ℂ := YoungTransverse.amplitudeIntegral F t
  let B : ℝ := C_T * M / (1 + |t|) ^ J₂
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hf : ContDiff ℝ ∞ f :=
    YoungTransverse.amplitudeIntegral_contDiff hL hF hsupport t
  have hbound : ∀ n : ℕ, n ≤ J₁ → ∀ x ∈ Icc (-A) A,
      ‖iteratedDeriv n f x‖ ≤ B := by
    intro n hn x hx
    exact (hTransverse F hF hsupport M hM
      (fun k hk z => hderiv k (by omega) z) t n hn).2 x
  have hleft : ∀ n : ℕ, n < J₁ → iteratedDeriv n f (-A) = 0 := by
    intro n hn
    exact (YoungTransverse.amplitudeIntegral_iteratedDeriv_endpoints hL hsupport t n).1
  have hright : ∀ n : ℕ, n < J₁ → iteratedDeriv n f A = 0 := by
    intro n hn
    exact (YoungTransverse.amplitudeIntegral_iteratedDeriv_endpoints hL hsupport t n).2
  have hI := hPure α f hf B hB hbound hleft hright
  have hnorm :
      ‖youngCubicMellinKernel F U V q (1 / 2 : ℂ)
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
        (Real.sqrt U * Real.sqrt V) *
          ‖∫ x in -A..A, youngLogExponential α 0 x * f x‖ := by
    have heq := congrArg (fun z : ℂ => ‖z‖)
      (youngCubicMellinKernel_eq_transverse_interval hL hF.continuous hsupport hU hV q 0 t)
    rw [norm_mul, young_central_log_scale_norm] at heq
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, zero_div, zero_add] using heq
  rw [hnorm]
  calc
    _ ≤ (Real.sqrt U * Real.sqrt V) * (C_A * B / (1 + |α|) ^ J₁) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by
      dsimp only [B, α]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The actual kernel at s1=1, with the signed pure phase left explicit.
The reweighting, derivative bounds and support gap are discharged here. -/
theorem youngCubicMellinKernel_principal_residue_decay_signed
    (L : ℝ) (hL : 1 < L) (b₀ b₁ : ℝ) (J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ J₁ + J₂ → ∀ z : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 →
      ∀ σ ∈ Icc b₀ b₁, ∀ t : ℝ,
        ‖youngCubicMellinKernel F U V q 1 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * M * U * V ^ σ /
            ((1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨C₀, hC₀, hcentral⟩ := youngCubicMellinKernel_pure_phase_decay_signed L hL J₁ J₂
  have hLpos : 0 < L := zero_lt_one.trans hL
  obtain ⟨Cw, hCw, hweight⟩ := mellinReweightedAmplitude_uniform_derivatives hLpos
    (1 / 2) (1 / 2) (b₀ - 1 / 2) (b₁ - 1 / 2) (J₁ + J₂)
  refine ⟨C₀ * Cw, mul_pos hC₀ hCw, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q hq σ hσ t
  let a : ℝ := 1 - 1 / 2
  let b : ℝ := σ - 1 / 2
  let G : ℝ × ℝ → ℂ := mellinReweightedAmplitude F (a : ℂ) (b : ℂ)
  have ha : a ∈ Icc (1 / 2 : ℝ) (1 / 2) := by dsimp only [a]; norm_num
  have hb : b ∈ Icc (b₀ - 1 / 2) (b₁ - 1 / 2) := by
    dsimp only [b]
    exact ⟨sub_le_sub_right hσ.1 _, sub_le_sub_right hσ.2 _⟩
  have hG : ContDiff ℝ ∞ G := mellinReweightedAmplitude_contDiff hLpos hF hsupport _ _
  have hGsupp : SupportedInPositiveBox L G := mellinReweightedAmplitude_supported hsupport _ _
  have hGderiv : ∀ n : ℕ, n ≤ J₁ + J₂ → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ n G z‖ ≤ Cw * M := by
    intro n hn z
    exact hweight F hF hsupport M hM hderiv a ha b hb n hn z
  have hbase := hcentral G hG hGsupp (Cw * M) (mul_nonneg hCw.le hM)
    hGderiv U V hU hV q hq t
  have hs₁ : (1 / 2 : ℂ) + (a : ℂ) = 1 := by
    dsimp only [a]
    push_cast
    ring
  have hs₂ : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ) =
      (σ : ℂ) + (t : ℂ) * Complex.I := by
    dsimp only [b]
    push_cast
    ring
  have hshift := youngCubicMellinKernel_shift F hU hV q
    (1 / 2 : ℂ) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (a : ℂ) (b : ℂ)
  rw [hs₁, hs₂] at hshift
  calc
    _ = (U ^ a * V ^ b) *
        ‖youngCubicMellinKernel G U V q (1 / 2 : ℂ)
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hshift, norm_mul, norm_mul, norm_exp_log_real_mul hU, norm_exp_log_real_mul hV]
    _ ≤ (U ^ a * V ^ b) *
        (C₀ * (Cw * M) * Real.sqrt U * Real.sqrt V /
          ((1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ * (1 + |t|) ^ J₂)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (C₀ * Cw) * M * (U ^ a * Real.sqrt U) * (V ^ b * Real.sqrt V) /
        ((1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ * (1 + |t|) ^ J₂) := by ring
    _ = _ := by
      dsimp only [a, b]
      rw [rpow_shift_mul_sqrt hU, rpow_shift_mul_sqrt hV, Real.rpow_one]

/-- The joint envelope in the principal-residue argument. The constant
depends only on L, the fixed real-part interval and the two decay orders.
It is selected before the amplitude, its derivative bound, both positive
scales, the nonzero signed rational parameter and either remaining variable.
The zero values of either decay order require no additional derivative. -/
theorem youngCubicMellinKernel_principal_residue_rapid_decay
    (L : ℝ) (hL : 1 < L) (b₀ b₁ : ℝ) (J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ J₁ + J₂ → ∀ z : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 →
      ∀ σ ∈ Icc b₀ b₁, ∀ t : ℝ,
        ‖youngCubicMellinKernel F U V q 1 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * M * U * V ^ σ /
            ((1 + U ^ 3 / (V * |(q : ℝ)|)) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨C, hC, hbound⟩ :=
    youngCubicMellinKernel_principal_residue_decay_signed L hL b₀ b₁ J₁ J₂
  refine ⟨C, hC, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q hq σ hσ t
  have hbase := hbound F hF hsupport M hM hderiv U V hU hV q hq σ hσ t
  let R : ℝ := U ^ 3 / (V * |(q : ℝ)|)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hphase : |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| = 2 * Real.pi * R :=
    young_cubic_phase_abs hU hV q
  have hphase_lower : 1 + R ≤ 1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| := by
    rw [hphase]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hmul := mul_le_mul_of_nonneg_right hpi hR
    linarith
  have hpow : (1 + R) ^ J₁ ≤
      (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ :=
    pow_le_pow_left₀ (by positivity) hphase_lower J₁
  have hden : (1 + R) ^ J₁ * (1 + |t|) ^ J₂ ≤
      (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ J₁ * (1 + |t|) ^ J₂ :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  apply hbase.trans
  exact div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (1 + R) ^ J₁ * (1 + |t|) ^ J₂) hden

#print axioms youngCubicMellinKernel_pure_phase_decay_signed
#print axioms youngCubicMellinKernel_principal_residue_decay_signed
#print axioms youngCubicMellinKernel_principal_residue_rapid_decay

end EllipticFirstMoment
