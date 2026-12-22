import EllipticFirstMoment.RawActualMellinArbitraryDecay
import EllipticFirstMoment.RawSignedMellinPhase

set_option autoImplicit false

/-!
# Arbitrary Mellin decay on the original signed dyadic branch

The nonzero original k profile gives K < |k| < 4*K and kappa = |k|/K
in [1,4]. The exact rational phase denominator is -epsilon*c*|k|^2/D^3.
The existing phase identity cancels D from its ratio, leaving
R = H^3/(c*P*|k|^2). Thus R0/16 <= R <= R0 for R0 = H^3/(c*P*K^2).

The square-root estimate loses the explicit factor 4. The longitudinal
far estimate uses the same support-dependent coefficient multiplying
1+R0. The actual amplitude, its input Schwartz seminorm, and the original
sqrt((H/D)*P) scale are retained. All positive scales are allowed.

No kernel estimate, derivative estimate, or arithmetic mean square is a
caller premise. Development source awaiting compilation and axiom audit.
-/

namespace EllipticFirstMoment.RawDyadic

open MeasureTheory Set
open scoped SchwartzMap ContDiff BigOperators

/-- The actual smooth profile has width four. No sharp width-two interval
or lower bound of one on a scale is introduced. -/
theorem rawMellinRatio_comparison_of_positiveProfile
    {H P K : ℝ} (hH : 0 ≤ H) (hP : 0 < P) (hK : 0 < K)
    {c : ℕ} (hc : 0 < c) (k : ℤ)
    (hprofile : positiveProfile (|(k : ℝ)| / K) ≠ 0) :
    H ^ 3 / ((c : ℝ) * P * K ^ 2) / 16 ≤
        H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2) ∧
      H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2) ≤
        H ^ 3 / ((c : ℝ) * P * K ^ 2) := by
  have hs := positiveProfile_support hprofile
  have hnlo : K < (k.natAbs : ℝ) := by
    simpa only [one_mul, Nat.cast_natAbs, Int.cast_abs] using
      (lt_div_iff₀ hK).mp hs.1
  have hnhi : (k.natAbs : ℝ) < 4 * K := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (div_lt_iff₀ hK).mp hs.2
  have hn : 0 < (k.natAbs : ℝ) := hK.trans hnlo
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hnum : 0 ≤ H ^ 3 := pow_nonneg hH 3
  have hden : 0 < (c : ℝ) * P * (k.natAbs : ℝ) ^ 2 := by positivity
  constructor
  · calc
      _ = H ^ 3 / ((c : ℝ) * P * (4 * K) ^ 2) := by
        rw [div_div]
        congr 1
        ring
      _ ≤ _ := div_le_div_of_nonneg_left hnum hden
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn.le hnhi.le 2) (mul_nonneg hcR.le hP.le))
  · exact div_le_div_of_nonneg_left hnum (by positivity)
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hK.le hnlo.le 2) (mul_nonneg hcR.le hP.le))

/-- The factor four remains valid when either phase ratio is below one. -/
theorem div_sqrt_le_four_of_sixteenth_le {R₀ R M : ℝ}
    (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M) (hR : R₀ / 16 ≤ R) :
    M / Real.sqrt (1 + R) ≤ (4 * M) / Real.sqrt (1 + R₀) := by
  have hroot : Real.sqrt (1 + R₀) / 4 ≤ Real.sqrt (1 + R) := by
    have h := Real.sqrt_le_sqrt (show (1 + R₀) / 16 ≤ 1 + R by linarith)
    have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rw [Real.sqrt_div (by positivity : 0 ≤ 1 + R₀), h16] at h
    exact h
  calc
    _ ≤ M / (Real.sqrt (1 + R₀) / 4) :=
      div_le_div_of_nonneg_left hM (by positivity) hroot
    _ = _ := by
      rw [div_div_eq_mul_div]
      ring

/-- The original signed phase and the actual profile give the manuscript
ratio R0 with square-root loss four and an unchanged far threshold.
The constants and seminorm precede every arithmetic and dyadic parameter. -/
theorem actualMellinKernel_signed_arbitrary_decay (J Kdecay B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C_s C_f : ℝ, 0 < C_s ∧ 0 < C_f ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ c D : ℕ, 0 < c → 0 < D → ∀ k : ℤ,
        positiveProfile (|(k : ℝ)| / K) ≠ 0 →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ t₁ t₂ : ℝ,
        (‖actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
            (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
            ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
            ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          (4 * C_s * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * Real.sqrt ((H / (D : ℝ)) * P) /
              Real.sqrt (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) /
                (1 + |t₁ / 3 + t₂|) ^ Kdecay) ∧
        (6 * Real.exp (3 * YoungTransverse.horizontalRadius 4) * (1 + 2 * Real.pi) *
            (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) < |t₁| →
          ‖actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
              (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
              ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
              ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
            (C_f * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ B) * Real.sqrt ((H / (D : ℝ)) * P) / |t₁| ^ J /
                (1 + |t₁ / 3 + t₂|) ^ Kdecay) := by
  obtain ⟨S, C_s, C_f, hC_s, hC_f, hKernel⟩ :=
    actualMellinKernel_arbitrary_decay J Kdecay B
  refine ⟨S, C_s, C_f, hC_s, hC_f, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε t₁ t₂
  have hs := positiveProfile_support hprofile
  have hκ : |(k : ℝ)| / K ∈ Icc (1 : ℝ) 4 := ⟨hs.1.le, hs.2.le⟩
  have hk : k ≠ 0 := by
    intro hk
    subst k
    norm_num at hs
  have hεreal : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hQ : 0 < c * k.natAbs ^ 2 :=
    mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)
  have hU : 0 < H / (D : ℝ) := div_pos hH (Nat.cast_pos.mpr hD)
  obtain ⟨hsqrt, hfar⟩ := hKernel X Y (|(k : ℝ)| / K) (ε : ℝ) εK
    hX hY hκ hεreal hεK w (H / (D : ℝ)) P hU hP
    (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
    (rawSignedPhaseDenominator_ne_zero hQ hD hε) t₁ t₂
  have hratio := rawSignedPhaseDenominator_original_ratio hc hD k hk hε H P hP.ne'
  rw [hratio] at hsqrt hfar
  let R₀ : ℝ := H ^ 3 / ((c : ℝ) * P * K ^ 2)
  let R : ℝ := H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hcompare : R₀ / 16 ≤ R ∧ R ≤ R₀ :=
    rawMellinRatio_comparison_of_positiveProfile hH.le hP hK hc k hprofile
  let A : ℝ := (C_s * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ B) * Real.sqrt ((H / (D : ℝ)) * P)
  have hA : 0 ≤ A := by
    have hp := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [A]
    positivity
  constructor
  · calc
      _ ≤ A / Real.sqrt (1 + R) / (1 + |t₁ / 3 + t₂|) ^ Kdecay := hsqrt
      _ ≤ (4 * A) / Real.sqrt (1 + R₀) / (1 + |t₁ / 3 + t₂|) ^ Kdecay :=
        div_le_div_of_nonneg_right
          (div_sqrt_le_four_of_sixteenth_le hR₀ hA hcompare.1) (by positivity)
      _ = _ := by dsimp only [A, R₀]; ring
  · intro hfarRegion
    apply hfar
    have hshift : 1 + R ≤ 1 + R₀ := by linarith only [hcompare.2]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hshift (by positivity))
      hfarRegion

#print axioms rawMellinRatio_comparison_of_positiveProfile
#print axioms div_sqrt_le_four_of_sixteenth_le
#print axioms actualMellinKernel_signed_arbitrary_decay

end EllipticFirstMoment.RawDyadic
