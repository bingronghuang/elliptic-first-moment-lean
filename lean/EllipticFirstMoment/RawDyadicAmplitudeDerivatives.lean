import EllipticFirstMoment.RawDyadicAmplitude
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Uniform derivatives of the actual raw dyadic amplitude

For every N and J, the derivatives through order N of the actual amplitude
are bounded by C times a finite input Schwartz seminorm divided by
(1+X+Y)^J, at every point. The finite seminorm family and C are selected
before the nonnegative scales X,Y, κ in [1,4], both signs, and the weight.

On the fixed positive box, compactness bounds all needed derivatives of
the actual coordinate map (x/y,1/y). Quantitative linear and nonlinear
chain rules control the Fourier composition. The diagonal map norm and
frequency lower bound absorb its derivative growth into Fourier decay.
The fixed smooth compactly supported multiplier supplies the Leibniz
factors; outside the support box every amplitude derivative vanishes.
-/

namespace EllipticFirstMoment.RawDyadic

open Set Filter Topology
open scoped SchwartzMap ContDiff BigOperators

/-- One input seminorm family controls every Fourier derivative through N. -/
theorem fourierTwo_derivatives_through_decay (J N : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ i : ℕ, i ≤ N → ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun y : ℝ × ℝ => fourierTwo w y.1 y.2) z‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + ‖z‖) ^ J := by
  obtain ⟨S, C, hC, hbound⟩ := fourierTwo_input_seminorm_bound J N
  refine ⟨S, (2 : ℝ) ^ J * C, mul_pos (by positivity) hC, ?_⟩
  intro w i hi z
  have hs := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (J, N)) (k := J) (n := i) le_rfl hi
      (fourierTwoSchwartzCLM w) z
  rw [fourierTwoSchwartzCLM_coe] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left (hbound w)
    (by positivity : 0 ≤ (2 : ℝ) ^ J))
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + ‖z‖) J)).mpr
  simpa only [mul_assoc, mul_comm ((1 + ‖z‖) ^ J)] using hb

/-- Compactness supplies one bound for all orders i≤N of the actual
coordinate map, with derivatives taken on the open positive half plane. -/
theorem coordinateMap_within_derivatives_bounded (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, i ≤ N → ∀ z ∈ amplitudeBox,
      ‖iteratedFDerivWithin ℝ i coordinateMap positiveY z‖ ≤ M := by
  classical
  have hb (i : ℕ) : ∃ B : ℝ, ∀ z ∈ amplitudeBox,
      ‖iteratedFDerivWithin ℝ i coordinateMap positiveY z‖ ≤ B := by
    apply amplitudeBox_isCompact.exists_bound_of_continuousOn
    exact (coordinateMap_contDiffOn.continuousOn_iteratedFDerivWithin
      (by simp : (i : ℕ∞ω) ≤ ∞) positiveY_uniqueDiffOn).mono
        amplitudeBox_subset_positiveY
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

/-- The same common bound holds for ordinary derivatives on the box. -/
theorem coordinateMap_derivatives_bounded (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, i ≤ N → ∀ z ∈ amplitudeBox,
      ‖iteratedFDeriv ℝ i coordinateMap z‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := coordinateMap_within_derivatives_bounded N
  refine ⟨M, hM, ?_⟩
  intro i hi z hz
  have hzU := amplitudeBox_subset_positiveY hz
  have hdiff : ContDiffAt ℝ i coordinateMap z :=
    (coordinateMap_contDiffOn.contDiffAt
      (positiveY_isOpen.mem_nhds hzU)).of_le (by simp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv positiveY_uniqueDiffOn hdiff hzU]
  exact hb i hi z hz

/-- Linear scaling costs at most (M(1+‖L‖))^i for every positive order i≤N.
The geometric constant is independent of the linear map. -/
theorem coordinateMap_linear_derivatives_bounded (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      ∀ i : ℕ, 1 ≤ i → i ≤ N → ∀ z ∈ amplitudeBox,
        ‖iteratedFDerivWithin ℝ i (L ∘ coordinateMap) positiveY z‖ ≤
          (M * (1 + ‖L‖)) ^ i := by
  obtain ⟨M, hM, hb⟩ := coordinateMap_within_derivatives_bounded N
  refine ⟨M, hM, ?_⟩
  intro L i hi1 hiN z hz
  have hzU := amplitudeBox_subset_positiveY hz
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hD1 : 1 ≤ M * (1 + ‖L‖) := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M * (1 + ‖L‖) := mul_le_mul hM
        (le_add_of_nonneg_right (norm_nonneg L)) zero_le_one hM0
  calc
    _ ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ i coordinateMap positiveY z‖ :=
      L.norm_iteratedFDerivWithin_comp_left (coordinateMap_contDiffOn z hzU)
        positiveY_uniqueDiffOn hzU (by simp)
    _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hb i hiN z hz) (norm_nonneg L)
    _ ≤ M * (1 + ‖L‖) := by nlinarith
    _ ≤ (M * (1 + ‖L‖)) ^ i := by
      simpa only [pow_one] using pow_le_pow_right₀ hD1 hi1

/-- The actual Fourier composition after linear scaling of the fixed
coordinate map. Every derivative input to the chain rule is proved above;
the conclusion is uniform in L, w, n≤N and points of the fixed box. -/
theorem fourierTwo_coordinateMap_derivatives_bounded (N J : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ∀ w : 𝓢(ℝ × ℝ, ℂ),
        ∀ n : ℕ, n ≤ N → ∀ z ∈ amplitudeBox,
          ‖iteratedFDeriv ℝ n
            (fun y : ℝ × ℝ => fourierTwo w
              (L (coordinateMap y)).1 (L (coordinateMap y)).2) z‖ ≤
            C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
              (1 + ‖L‖) ^ N / (1 + ‖L (coordinateMap z)‖) ^ J := by
  obtain ⟨M, hM, hgeometry⟩ := coordinateMap_linear_derivatives_bounded N
  obtain ⟨S, C, hC, hFourier⟩ := fourierTwo_derivatives_through_decay J N
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨S, (N.factorial : ℝ) * C * M ^ N,
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) hC)
      (pow_pos hMpos N), ?_⟩
  intro L w n hn z hz
  let D : ℝ := M * (1 + ‖L‖)
  let A : ℝ := C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + ‖L (coordinateMap z)‖) ^ J
  have hD1 : 1 ≤ D := by
    dsimp only [D]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M * (1 + ‖L‖) := mul_le_mul hM
        (le_add_of_nonneg_right (norm_nonneg L)) zero_le_one hMpos.le
  have hA0 : 0 ≤ A := by
    exact div_nonneg (mul_nonneg hC.le (apply_nonneg _ _)) (by positivity)
  have hzU := amplitudeBox_subset_positiveY hz
  have hlinear : ContDiffOn ℝ ∞ (L ∘ coordinateMap) positiveY :=
    L.contDiff.comp_contDiffOn coordinateMap_contDiffOn
  have hcomposition : ContDiffOn ℝ ∞
      ((fun y : ℝ × ℝ => fourierTwo w y.1 y.2) ∘ (L ∘ coordinateMap)) positiveY :=
    (fourierTwo_contDiff w).comp_contDiffOn hlinear
  have hchain := norm_iteratedFDerivWithin_comp_le
    (s := positiveY) (t := (Set.univ : Set (ℝ × ℝ)))
    (n := n) (N := (∞ : ℕ∞ω))
    (fourierTwo_contDiff w).contDiffOn hlinear (by simp)
    uniqueDiffOn_univ positiveY_uniqueDiffOn (fun _ _ => Set.mem_univ _) hzU
    (C := A) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact hFourier w i (hi.trans hn) (L (coordinateMap z)))
    (fun i hi1 hi => hgeometry L i hi1 (hi.trans hn) z hz)
  have hdiff : ContDiffAt ℝ n
      ((fun y : ℝ × ℝ => fourierTwo w y.1 y.2) ∘ (L ∘ coordinateMap)) z :=
    (hcomposition.contDiffAt (positiveY_isOpen.mem_nhds hzU)).of_le (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv positiveY_uniqueDiffOn hdiff hzU] at hchain
  have hfactorial : (n.factorial : ℝ) ≤ (N.factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_le hn
  have hpower : D ^ n ≤ D ^ N := pow_le_pow_right₀ hD1 hn
  have hbound := hchain.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hfactorial hA0) hpower
      (pow_nonneg (zero_le_one.trans hD1) n)
      (mul_nonneg (Nat.cast_nonneg _) hA0))
  calc
    _ ≤ (N.factorial : ℝ) * A * D ^ N := by
      simpa only [Function.comp_def] using hbound
    _ = _ := by
      dsimp only [A, D]
      rw [mul_pow]
      ring

/-- The exact diagonal linear map separating the parameters from the
fixed coordinate map. -/
noncomputable def frequencyLinearMap (X Y κ εH εK : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((εH * X) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((εK * Y * κ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem frequencyLinearMap_apply (X Y κ εH εK : ℝ) (z : ℝ × ℝ) :
    frequencyLinearMap X Y κ εH εK z =
      (εH * X * z.1, εK * Y * κ * z.2) := rfl

theorem frequencyLinearMap_coordinateMap (X Y κ εH εK : ℝ) (z : ℝ × ℝ) :
    frequencyLinearMap X Y κ εH εK (coordinateMap z) =
      frequencyMap X Y κ εH εK z := by
  rw [frequencyLinearMap_apply]
  exact (frequencyMap_eq_coordinateMap X Y κ εH εK z).symm

theorem frequencyLinearMap_norm_le {X Y κ εH εK : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hκ : κ ∈ Icc (1 : ℝ) 4)
    (hεH : εH = 1 ∨ εH = -1) (hεK : εK = 1 ∨ εK = -1) :
    ‖frequencyLinearMap X Y κ εH εK‖ ≤ 4 * (X + Y) := by
  have hsH : |εH| = 1 := by rcases hεH with rfl | rfl <;> norm_num
  have hsK : |εK| = 1 := by rcases hεK with rfl | rfl <;> norm_num
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.1
  have hfst : ‖(εH * X) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ X := by
    calc
      _ = X * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := by
        rw [norm_smul]
        simp only [Real.norm_eq_abs, abs_mul, hsH, abs_of_nonneg hX, one_mul]
      _ ≤ X * 1 := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hX
      _ = X := mul_one _
  have hsnd : ‖(εK * Y * κ) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 4 * Y := by
    calc
      _ = (Y * κ) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
        rw [norm_smul]
        simp only [Real.norm_eq_abs, abs_mul, hsK, abs_of_nonneg hY,
          abs_of_nonneg hκ0, one_mul]
      _ ≤ (Y * κ) * 1 := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (mul_nonneg hY hκ0)
      _ ≤ 4 * Y := by nlinarith [mul_le_mul_of_nonneg_left hκ.2 hY]
  rw [frequencyLinearMap, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le (hfst.trans (by linarith)) (hsnd.trans (by linarith))

/-- Taking J+N Fourier decay absorbs the polynomial cost of differentiating
the frequency map, uniformly even when X or Y is smaller than one. -/
theorem fourierTwo_frequencyMap_derivatives_decay (N J : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ n : ℕ, n ≤ N → ∀ z ∈ amplitudeBox,
        ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ => fourierTwo w
          (frequencyMap X Y κ εH εK y).1 (frequencyMap X Y κ εH εK y).2) z‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J := by
  obtain ⟨S, C, hC, hb⟩ := fourierTwo_coordinateMap_derivatives_bounded N (J + N)
  refine ⟨S, C * (4 : ℝ) ^ N * (6 : ℝ) ^ (J + N), by positivity, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w n hn z hz
  let L := frequencyLinearMap X Y κ εH εK
  let A : ℝ := 1 + X + Y
  let B : ℝ := 1 + ‖frequencyMap X Y κ εH εK z‖
  let T : ℝ := 1 + ‖L‖
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hT : T ≤ 4 * A := by
    have hL := frequencyLinearMap_norm_le hX hY hκ hεH hεK
    dsimp only [T, L, A]
    linarith
  have hAB : A ≤ 6 * B := one_add_parameters_le_frequency hX hY hκ hεH hεK hz
  have hcomp := hb L w n hn z hz
  simp only [L, frequencyLinearMap_coordinateMap] at hcomp
  have hp : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hpow : T ^ N * A ^ J ≤ (4 : ℝ) ^ N * (6 : ℝ) ^ (J + N) * B ^ (J + N) := by
    calc
      _ ≤ (4 * A) ^ N * A ^ J := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hT0 hT N) (pow_nonneg hA.le J)
      _ = (4 : ℝ) ^ N * A ^ (J + N) := by
        rw [mul_pow, pow_add]
        ring
      _ ≤ (4 : ℝ) ^ N * (6 * B) ^ (J + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAB (J + N)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have habsorb : C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * T ^ N /
        B ^ (J + N) ≤
      (C * (4 : ℝ) ^ N * (6 : ℝ) ^ (J + N)) *
        (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / A ^ J := by
    apply (div_le_div_iff₀ (pow_pos hB (J + N)) (pow_pos hA J)).mpr
    have hh := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hp)
    convert hh using 1 <;> ring
  exact hcomp.trans habsorb

/-- The fixed multiplier contains precisely the real power and both
cutoffs in the actual amplitude, with their prescribed complex casts. -/
noncomputable def amplitudeMultiplier (z : ℝ × ℝ) : ℂ :=
  (Real.rpow z.2 (-(3 / 2 : ℝ)) : ℂ) *
    (positiveProfile z.1 : ℂ) * (rCutoff z.2 : ℂ)

theorem amplitudeMultiplier_support_subset :
    Function.support amplitudeMultiplier ⊆ amplitudeBox := by
  intro z hz
  have hx : positiveProfile z.1 ≠ 0 := by
    intro h
    exact hz (by simp only [amplitudeMultiplier, h, Complex.ofReal_zero, mul_zero, zero_mul])
  have hy : rCutoff z.2 ≠ 0 := by
    intro h
    exact hz (by simp only [amplitudeMultiplier, h, Complex.ofReal_zero, mul_zero])
  exact ⟨⟨(positiveProfile_support hx).1.le, (positiveProfile_support hx).2.le⟩,
    ⟨(rCutoff_support hy).1.le, (rCutoff_support hy).2.le⟩⟩

theorem amplitudeMultiplier_hasCompactSupport : HasCompactSupport amplitudeMultiplier := by
  refine HasCompactSupport.intro amplitudeBox_isCompact ?_
  intro z hz
  by_contra h
  exact hz (amplitudeMultiplier_support_subset h)

theorem amplitudeMultiplier_contDiff : ContDiff ℝ ∞ amplitudeMultiplier := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ amplitudeBox
  · have hy : z.2 ≠ 0 := (amplitudeBox_subset_positiveY hz).ne'
    have hpowR : ContDiffAt ℝ ∞
        (fun v : ℝ × ℝ => Real.rpow v.2 (-(3 / 2 : ℝ))) z :=
      contDiffAt_snd.rpow_const_of_ne hy
    have hpow : ContDiffAt ℝ ∞
        (fun v : ℝ × ℝ => (Real.rpow v.2 (-(3 / 2 : ℝ)) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hpowR
    have hx : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (positiveProfile v.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (positiveProfile_contDiff.comp contDiff_fst)
    have ht : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (rCutoff v.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (rCutoff_contDiff.comp contDiff_snd)
    exact (hpow.mul hx.contDiffAt).mul ht.contDiffAt
  · have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)) z := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [amplitudeBox_isClosed.isOpen_compl.mem_nhds hz] with v hv
    by_contra h
    exact hv (amplitudeMultiplier_support_subset h)

theorem amplitudeMultiplier_derivatives_bounded (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : ℕ, i ≤ N → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i amplitudeMultiplier z‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := amplitudeMultiplier_hasCompactSupport.exists_bound_iteratedFDeriv
    amplitudeMultiplier_contDiff N
  refine ⟨M + 1, by linarith, ?_⟩
  intro i hi z
  exact (hb i hi z).trans (by linarith)

theorem amplitude_eq_multiplier_mul (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) :
    amplitude w X Y κ εH εK = fun z : ℝ × ℝ =>
      amplitudeMultiplier z * fourierTwo w
        (frequencyMap X Y κ εH εK z).1 (frequencyMap X Y κ εH εK z).2 := by
  funext z
  simp only [amplitude, amplitudeMultiplier]
  ring

theorem amplitude_derivative_eq_zero_off_box
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ) (n : ℕ)
    {z : ℝ × ℝ} (hz : z ∉ amplitudeBox) :
    iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z = 0 := by
  by_contra h
  exact hz (amplitude_tsupport_subset w X Y κ εH εK
    (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := amplitude w X Y κ εH εK) n h))

/-- The complete uniform finite-order derivative bound for the actual
amplitude. The finite seminorm family and positive constant precede every
scale, sign, Schwartz weight, derivative order and evaluation point. -/
theorem amplitude_derivatives_decay (N J : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J := by
  obtain ⟨S, C, hC, hFourier⟩ := fourierTwo_frequencyMap_derivatives_decay N J
  obtain ⟨M, hM, hMultiplier⟩ := amplitudeMultiplier_derivatives_bounded N
  refine ⟨S, (2 : ℝ) ^ N * M * C, by positivity, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w n hn z
  have hp : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hA : 0 < 1 + X + Y := by positivity
  by_cases hz : z ∈ amplitudeBox
  · let F : (ℝ × ℝ) → ℂ := fun y => fourierTwo w
        (frequencyMap X Y κ εH εK y).1 (frequencyMap X Y κ εH εK y).2
    let B : ℝ := C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ J
    have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hC.le hp) (pow_pos hA J).le
    have hzU := amplitudeBox_subset_positiveY hz
    have hF : ContDiffOn ℝ ∞ F positiveY := by
      intro v hv
      exact ((fourierTwo_contDiff w).contDiffAt.comp v
        (frequencyMap_contDiffAt X Y κ εH εK (show v.2 ≠ 0 from hv.ne'))).contDiffWithinAt
    have hboundM (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i amplitudeMultiplier positiveY z‖ ≤ M := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv positiveY_uniqueDiffOn
        (amplitudeMultiplier_contDiff.contDiffAt.of_le (by simp)) hzU]
      exact hMultiplier i hi z
    have hboundF (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i F positiveY z‖ ≤ B := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv positiveY_uniqueDiffOn
        ((hF.contDiffAt (positiveY_isOpen.mem_nhds hzU)).of_le (by simp)) hzU]
      exact hFourier X Y κ εH εK hX hY hκ hεH hεK w i hi z hz
    have hleib := norm_iteratedFDerivWithin_mul_le
      (n := n) (N := (∞ : ℕ∞ω)) amplitudeMultiplier_contDiff.contDiffOn hF
      positiveY_uniqueDiffOn hzU (by simp)
    have heq : (fun y => amplitudeMultiplier y * F y) = amplitude w X Y κ εH εK :=
      (amplitude_eq_multiplier_mul w X Y κ εH εK).symm
    rw [heq, iteratedFDerivWithin_eq_iteratedFDeriv positiveY_uniqueDiffOn
      ((amplitude_contDiff w X Y κ εH εK).contDiffAt.of_le (by simp)) hzU] at hleib
    have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i amplitudeMultiplier positiveY z‖ *
        ‖iteratedFDerivWithin ℝ (n - i) F positiveY z‖) ≤
        (2 : ℝ) ^ n * M * B := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M * B := by
          apply Finset.sum_le_sum
          intro i hi
          have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
          have hniN : n - i ≤ N := (Nat.sub_le n i).trans hn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hboundM i hiN) (Nat.cast_nonneg _))
            (hboundF (n - i) hniN) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hM.le)
        _ = _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hchoose]
    calc
      _ ≤ (2 : ℝ) ^ n * M * B := hleib.trans hsum
      _ ≤ (2 : ℝ) ^ N * M * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hM.le) hB0
      _ = _ := by dsimp only [B]; ring
  · rw [amplitude_derivative_eq_zero_off_box w X Y κ εH εK n hz, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) hp) (pow_pos hA J).le

#print axioms fourierTwo_derivatives_through_decay
#print axioms coordinateMap_within_derivatives_bounded
#print axioms coordinateMap_derivatives_bounded
#print axioms coordinateMap_linear_derivatives_bounded
#print axioms fourierTwo_coordinateMap_derivatives_bounded
#print axioms frequencyLinearMap
#print axioms frequencyLinearMap_apply
#print axioms frequencyLinearMap_coordinateMap
#print axioms frequencyLinearMap_norm_le
#print axioms fourierTwo_frequencyMap_derivatives_decay
#print axioms amplitudeMultiplier
#print axioms amplitudeMultiplier_support_subset
#print axioms amplitudeMultiplier_hasCompactSupport
#print axioms amplitudeMultiplier_contDiff
#print axioms amplitudeMultiplier_derivatives_bounded
#print axioms amplitude_eq_multiplier_mul
#print axioms amplitude_derivative_eq_zero_off_box
#print axioms amplitude_derivatives_decay

end EllipticFirstMoment.RawDyadic
