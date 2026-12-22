import EllipticFirstMoment.RawPositiveDyadicCutoff
import EllipticFirstMoment.FourierTwoSchwartz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

/-!
# The actual normalized raw dyadic amplitude

The radial cutoff is one on [1,2] and supported inside (1/2,5/2).
Together with the actual positive dyadic profile it localizes the
Fourier amplitude to the fixed box [1,4] × [1/2,5/2]. The formula is
globally smooth: off the box it vanishes on a neighbourhood, so its
division by y and the real power at y=0 cause no singularity.

The frequency comparison and exact gcd rescaling are proved here.
Quantitative higher-derivative estimates are not hypotheses of this file.
Development source outside batch 008; awaiting successful compilation.
-/

namespace EllipticFirstMoment.RawDyadic

open Set Filter Topology
open scoped SchwartzMap ContDiff

noncomputable def rCutoff (y : ℝ) : ℝ := cutoff (2 * y - 3)

theorem rCutoff_nonneg (y : ℝ) : 0 ≤ rCutoff y := cutoff_nonneg (2 * y - 3)

theorem rCutoff_le_one (y : ℝ) : rCutoff y ≤ 1 := cutoff_le_one (2 * y - 3)

theorem rCutoff_one {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 2) : rCutoff y = 1 := by
  change cutoff (2 * y - 3) = 1
  apply cutoff_one
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

theorem rCutoff_zero_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) : rCutoff y = 0 := by
  change cutoff (2 * y - 3) = 0
  apply cutoff_zero
  rw [abs_of_nonpos (show 2 * y - 3 ≤ 0 by linarith)]
  linarith

theorem rCutoff_zero_of_five_halves_le {y : ℝ} (hy : 5 / 2 ≤ y) : rCutoff y = 0 := by
  change cutoff (2 * y - 3) = 0
  apply cutoff_zero
  rw [abs_of_nonneg (show 0 ≤ 2 * y - 3 by linarith)]
  linarith

theorem rCutoff_support {y : ℝ} (hy : rCutoff y ≠ 0) :
    1 / 2 < y ∧ y < 5 / 2 := by
  exact ⟨lt_of_not_ge (fun h => hy (rCutoff_zero_of_le_half h)),
    lt_of_not_ge (fun h => hy (rCutoff_zero_of_five_halves_le h))⟩

theorem rCutoff_tsupport_subset : tsupport rCutoff ⊆ Icc (1 / 2 : ℝ) (5 / 2) := by
  change closure (Function.support rCutoff) ⊆ Icc (1 / 2 : ℝ) (5 / 2)
  apply closure_minimal ?_ isClosed_Icc
  intro y hy
  exact ⟨(rCutoff_support hy).1.le, (rCutoff_support hy).2.le⟩

theorem rCutoff_hasCompactSupport : HasCompactSupport rCutoff := by
  refine HasCompactSupport.intro
    (isCompact_Icc : IsCompact (Icc (1 / 2 : ℝ) (5 / 2))) ?_
  intro y hy
  by_contra h
  exact hy ⟨(rCutoff_support h).1.le, (rCutoff_support h).2.le⟩

theorem rCutoff_contDiff : ContDiff ℝ ∞ rCutoff := by
  have hlin : ContDiff ℝ ∞ (fun y : ℝ => 2 * y - 3) :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (2 : ℝ))).mul contDiff_id).sub
      contDiff_const
  exact cutoff_contDiff.comp hlin

theorem rCutoff_div_one {P r : ℝ} (hP : 0 < P) (hr : P ≤ r ∧ r ≤ 2 * P) :
    rCutoff (r / P) = 1 := by
  apply rCutoff_one
  exact ⟨(le_div_iff₀ hP).mpr (by simpa only [one_mul] using hr.1),
    (div_le_iff₀ hP).mpr hr.2⟩

def positiveY : Set (ℝ × ℝ) := {z | 0 < z.2}

noncomputable def amplitudeBox : Set (ℝ × ℝ) :=
  Icc (1 : ℝ) 4 ×ˢ Icc (1 / 2 : ℝ) (5 / 2)

noncomputable def coordinateMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / z.2, 1 / z.2)

noncomputable def frequencyMap (X Y κ εH εK : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (εH * X * z.1 / z.2, εK * Y * κ / z.2)

theorem positiveY_isOpen : IsOpen positiveY := by
  change IsOpen (Prod.snd ⁻¹' Ioi (0 : ℝ))
  exact isOpen_Ioi.preimage continuous_snd

theorem positiveY_uniqueDiffOn : UniqueDiffOn ℝ positiveY :=
  positiveY_isOpen.uniqueDiffOn

theorem amplitudeBox_isCompact : IsCompact amplitudeBox :=
  isCompact_Icc.prod isCompact_Icc

theorem amplitudeBox_isClosed : IsClosed amplitudeBox :=
  isClosed_Icc.prod isClosed_Icc

theorem amplitudeBox_subset_positiveY : amplitudeBox ⊆ positiveY := by
  intro z hz
  change 0 < z.2
  have hy := hz.2.1
  linarith

theorem coordinateMap_contDiffOn : ContDiffOn ℝ ∞ coordinateMap positiveY := by
  have hne : ∀ z ∈ positiveY, z.2 ≠ 0 := fun z hz =>
    (show 0 < z.2 from hz).ne'
  have hx : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 / z.2) positiveY :=
    contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn hne
  have hy : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (1 : ℝ) / z.2) positiveY :=
    contDiff_const.contDiffOn.div contDiff_snd.contDiffOn hne
  exact hx.prodMk hy

theorem frequencyMap_eq_coordinateMap (X Y κ εH εK : ℝ) (z : ℝ × ℝ) :
    frequencyMap X Y κ εH εK z =
      (εH * X * (coordinateMap z).1, εK * Y * κ * (coordinateMap z).2) := by
  ext <;> simp only [frequencyMap, coordinateMap, div_eq_mul_inv, one_mul, mul_assoc]

theorem frequencyMap_contDiffAt (X Y κ εH εK : ℝ) {z : ℝ × ℝ}
    (hy : z.2 ≠ 0) : ContDiffAt ℝ ∞ (frequencyMap X Y κ εH εK) z := by
  have hx : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => εH * X * v.1 / v.2) z :=
    ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => εH * X) z).mul
      contDiffAt_fst).div contDiffAt_snd hy
  have ht : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => εK * Y * κ / v.2) z :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => εK * Y * κ) z).div
      contDiffAt_snd hy
  exact hx.prodMk ht

/-- The real r-weight and both real cutoffs are explicitly cast to ℂ. -/
noncomputable def amplitude (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y κ εH εK : ℝ) (z : ℝ × ℝ) : ℂ :=
  (Real.rpow z.2 (-(3 / 2 : ℝ)) : ℂ) *
    fourierTwo w (frequencyMap X Y κ εH εK z).1 (frequencyMap X Y κ εH εK z).2 *
    (positiveProfile z.1 : ℂ) * (rCutoff z.2 : ℂ)

theorem amplitude_support_subset (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    Function.support (amplitude w X Y κ εH εK) ⊆ amplitudeBox := by
  intro z hz
  have hx : positiveProfile z.1 ≠ 0 := by
    intro h
    exact hz (by simp only [amplitude, h, Complex.ofReal_zero, mul_zero, zero_mul])
  have hy : rCutoff z.2 ≠ 0 := by
    intro h
    exact hz (by simp only [amplitude, h, Complex.ofReal_zero, mul_zero])
  exact ⟨⟨(positiveProfile_support hx).1.le, (positiveProfile_support hx).2.le⟩,
    ⟨(rCutoff_support hy).1.le, (rCutoff_support hy).2.le⟩⟩

theorem amplitude_tsupport_subset (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    tsupport (amplitude w X Y κ εH εK) ⊆ amplitudeBox := by
  exact closure_minimal (amplitude_support_subset w X Y κ εH εK) amplitudeBox_isClosed

/-- This is exactly the support inclusion defining SupportedInPositiveBox 4,
without importing the separate Mellin kernel module. -/
theorem amplitude_support_subset_positiveBoxFour
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    Function.support (amplitude w X Y κ εH εK) ⊆
      Icc (1 / 4 : ℝ) 4 ×ˢ Icc (1 / 4 : ℝ) 4 := by
  intro z hz
  have hb := amplitude_support_subset w X Y κ εH εK hz
  exact ⟨⟨by linarith [hb.1.1], hb.1.2⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

theorem amplitude_hasCompactSupport (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    HasCompactSupport (amplitude w X Y κ εH εK) := by
  refine HasCompactSupport.intro amplitudeBox_isCompact ?_
  intro z hz
  by_contra h
  exact hz (amplitude_support_subset w X Y κ εH εK h)

theorem amplitude_contDiffAt_of_snd_ne_zero
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) {z : ℝ × ℝ}
    (hy : z.2 ≠ 0) : ContDiffAt ℝ ∞ (amplitude w X Y κ εH εK) z := by
  have hpowR : ContDiffAt ℝ ∞
      (fun v : ℝ × ℝ => Real.rpow v.2 (-(3 / 2 : ℝ))) z :=
    contDiffAt_snd.rpow_const_of_ne hy
  have hpow : ContDiffAt ℝ ∞
      (fun v : ℝ × ℝ => (Real.rpow v.2 (-(3 / 2 : ℝ)) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hpowR
  have hfourier : ContDiffAt ℝ ∞
      (fun v : ℝ × ℝ => fourierTwo w
        (frequencyMap X Y κ εH εK v).1 (frequencyMap X Y κ εH εK v).2) z :=
    (fourierTwo_contDiff w).contDiffAt.comp z (frequencyMap_contDiffAt X Y κ εH εK hy)
  have hx : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (positiveProfile v.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (positiveProfile_contDiff.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (rCutoff v.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (rCutoff_contDiff.comp contDiff_snd)
  exact ((hpow.mul hfourier).mul hx.contDiffAt).mul ht.contDiffAt

theorem amplitude_contDiff (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    ContDiff ℝ ∞ (amplitude w X Y κ εH εK) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ amplitudeBox
  · exact amplitude_contDiffAt_of_snd_ne_zero w X Y κ εH εK
      (show z.2 ≠ 0 from (amplitudeBox_subset_positiveY hz).ne')
  · have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)) z := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [amplitudeBox_isClosed.isOpen_compl.mem_nhds hz] with v hv
    by_contra h
    exact hv (amplitude_support_subset w X Y κ εH εK h)

/-- On the actual support box, the Fourier frequency controls both
essential-length ratios uniformly in the two signs and κ∈[1,4]. -/
theorem one_add_parameters_le_frequency {X Y κ εH εK : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hκ : κ ∈ Icc (1 : ℝ) 4)
    (hεH : εH = 1 ∨ εH = -1) (hεK : εK = 1 ∨ εK = -1)
    {z : ℝ × ℝ} (hz : z ∈ amplitudeBox) :
    1 + X + Y ≤ 6 * (1 + ‖frequencyMap X Y κ εH εK z‖) := by
  have hx : 0 < z.1 := lt_of_lt_of_le (by norm_num) hz.1.1
  have hy : 0 < z.2 := amplitudeBox_subset_positiveY hz
  have hκpos : 0 ≤ κ := le_trans (by norm_num) hκ.1
  have hsH : |εH| = 1 := by rcases hεH with rfl | rfl <;> norm_num
  have hsK : |εK| = 1 := by rcases hεK with rfl | rfl <;> norm_num
  have hfst := norm_fst_le (frequencyMap X Y κ εH εK z)
  have hsnd := norm_snd_le (frequencyMap X Y κ εH εK z)
  simp only [frequencyMap, Real.norm_eq_abs, abs_div, abs_mul, hsH, hsK,
    abs_of_nonneg hX, abs_of_nonneg hY, abs_of_nonneg hκpos,
    abs_of_pos hx, abs_of_pos hy, one_mul] at hfst hsnd
  have hn : 0 ≤ ‖frequencyMap X Y κ εH εK z‖ := norm_nonneg _
  have hxy : X * z.1 ≤ ‖frequencyMap X Y κ εH εK z‖ * z.2 :=
    (div_le_iff₀ hy).mp hfst
  have hyy : Y * κ ≤ ‖frequencyMap X Y κ εH εK z‖ * z.2 :=
    (div_le_iff₀ hy).mp hsnd
  have htop := mul_le_mul_of_nonneg_left hz.2.2 hn
  have hXlow : X ≤ X * z.1 := le_mul_of_one_le_right hX hz.1.1
  have hYlow : Y ≤ Y * κ := le_mul_of_one_le_right hY hκ.1
  nlinarith

/-- The normalized gcd coordinate uses H'=H/L. This is an exact identity
even before restricting to the positive signed block. -/
theorem gcd_rescaled_coordinate (H L ε z : ℝ) :
    ε * z / (H / L) = ε * (L * z) / H := by
  rw [div_div_eq_mul_div]
  ring

theorem frequencyMap_rescale (A B c H K P L κ εH εK z r : ℝ)
    (hc : c ≠ 0) (hH : H ≠ 0) (hP : P ≠ 0) (hL : L ≠ 0) (hr : r ≠ 0)
    (hεH : εH = 1 ∨ εH = -1) :
    frequencyMap (A * H / (c * P)) (B * K / (c * P)) κ εH εK
        (εH * z / (H / L), r / P) =
      (A * (L * z) / (c * r), B * (εK * K * κ) / (c * r)) := by
  rcases hεH with rfl | rfl <;> apply Prod.ext <;>
    dsimp only [frequencyMap] <;> field_simp [hc, hH, hP, hL, hr] <;> ring

/-- Exact identification with the original r-weight and Fourier
arguments, with the radial cutoff still displayed. -/
theorem amplitude_rescale (w : 𝓢(ℝ × ℝ, ℂ)) (A B c H K P L κ εH εK z r : ℝ)
    (hc : c ≠ 0) (hH : H ≠ 0) (hP : P ≠ 0) (hL : L ≠ 0) (hr : r ≠ 0)
    (hεH : εH = 1 ∨ εH = -1) :
    amplitude w (A * H / (c * P)) (B * K / (c * P)) κ εH εK
        (εH * z / (H / L), r / P) =
      (Real.rpow (P / r) (3 / 2 : ℝ) : ℂ) *
        fourierTwo w (A * (L * z) / (c * r)) (B * (εK * K * κ) / (c * r)) *
        (positiveProfile (εH * (L * z) / H) : ℂ) * (rCutoff (r / P) : ℂ) := by
  have hf := frequencyMap_rescale A B c H K P L κ εH εK z r hc hH hP hL hr hεH
  have hpow : Real.rpow (r / P) (-(3 / 2 : ℝ)) =
      Real.rpow (P / r) (3 / 2 : ℝ) := by
    change (r / P) ^ (-(3 / 2 : ℝ)) = (P / r) ^ (3 / 2 : ℝ)
    rw [Real.rpow_neg_eq_inv_rpow, inv_div]
  unfold amplitude
  simp only [hf]
  simp only [gcd_rescaled_coordinate, hpow]

/-- Specialization to the actual integer h=d₀ez and H'=H/(d₀e).
All integer factors are explicitly cast to the real normalized coordinates. -/
theorem amplitude_gcd_rescale (w : 𝓢(ℝ × ℝ, ℂ))
    (A B c H K P κ εH εK r : ℝ) (d0 e : ℕ) (z : ℤ)
    (hc : c ≠ 0) (hH : H ≠ 0) (hP : P ≠ 0)
    (hd0 : 0 < d0) (he : 0 < e) (hr : r ≠ 0)
    (hεH : εH = 1 ∨ εH = -1) :
    amplitude w (A * H / (c * P)) (B * K / (c * P)) κ εH εK
        (εH * (z : ℝ) / (H / ((d0 * e : ℕ) : ℝ)), r / P) =
      (Real.rpow (P / r) (3 / 2 : ℝ) : ℂ) *
        fourierTwo w (A * (((d0 * e : ℕ) : ℝ) * (z : ℝ)) / (c * r))
          (B * (εK * K * κ) / (c * r)) *
        (positiveProfile (εH * (((d0 * e : ℕ) : ℝ) * (z : ℝ)) / H) : ℂ) *
        (rCutoff (r / P) : ℂ) := by
  exact amplitude_rescale w A B c H K P ((d0 * e : ℕ) : ℝ) κ εH εK (z : ℝ) r
    hc hH hP (Nat.cast_ne_zero.mpr (Nat.mul_pos hd0 he).ne') hr hεH

#print axioms rCutoff_nonneg
#print axioms rCutoff_le_one
#print axioms rCutoff_one
#print axioms rCutoff_zero_of_le_half
#print axioms rCutoff_zero_of_five_halves_le
#print axioms rCutoff_support
#print axioms rCutoff_tsupport_subset
#print axioms rCutoff_hasCompactSupport
#print axioms rCutoff_contDiff
#print axioms rCutoff_div_one
#print axioms positiveY_isOpen
#print axioms positiveY_uniqueDiffOn
#print axioms amplitudeBox_isCompact
#print axioms amplitudeBox_isClosed
#print axioms amplitudeBox_subset_positiveY
#print axioms coordinateMap_contDiffOn
#print axioms frequencyMap_eq_coordinateMap
#print axioms frequencyMap_contDiffAt
#print axioms amplitude_support_subset
#print axioms amplitude_tsupport_subset
#print axioms amplitude_support_subset_positiveBoxFour
#print axioms amplitude_hasCompactSupport
#print axioms amplitude_contDiffAt_of_snd_ne_zero
#print axioms amplitude_contDiff
#print axioms one_add_parameters_le_frequency
#print axioms gcd_rescaled_coordinate
#print axioms frequencyMap_rescale
#print axioms amplitude_rescale
#print axioms amplitude_gcd_rescale

end EllipticFirstMoment.RawDyadic
