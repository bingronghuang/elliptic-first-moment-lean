import EllipticFirstMoment.RawSignedMellinArbitraryDecay

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The actual central kernel at its longitudinal scale

The independently proved square-root bound and cubic far bound are
combined at the actual transition scale. The result retains both the
Schwartz seminorm and the transverse frequency t1/3+t2, and has the
cubic longitudinal weight required by RawJointWeightedProducts.
No oscillatory estimate is an input to the exported kernel theorem.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped SchwartzMap BigOperators

/-- This fixed support constant is at least one and at least the exact
threshold in the independently proved signed kernel estimate. -/
noncomputable def longitudinalConstant : ℝ :=
  max 1 (6 * Real.exp (3 * YoungTransverse.horizontalRadius 4) * (1 + 2 * Real.pi))

theorem longitudinalConstant_one_le : 1 ≤ longitudinalConstant := le_max_left _ _

private theorem cubic_envelope {v a b R T r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 1 ≤ R) (hRT : R ≤ T) (hr : 0 ≤ r)
    (hnear : v ≤ a / Real.sqrt R) (hfar : T < r → v ≤ b / r ^ 3) :
    v ≤ (8 * (a + b) / Real.sqrt R) / (1 + r / T) ^ 3 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT1 : 1 ≤ T := hR.trans hRT
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hroot : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hden : 0 < (1 + r / T) ^ 3 := by positivity
  apply (le_div_iff₀ hden).mpr
  by_cases hsmall : r ≤ T
  · have hq : 1 + r / T ≤ 2 := by
      have hh := (div_le_one hT).mpr hsmall
      linarith
    calc
      _ ≤ (a / Real.sqrt R) * (1 + r / T) ^ 3 :=
        mul_le_mul_of_nonneg_right hnear hden.le
      _ ≤ (a / Real.sqrt R) * 8 := by
        have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r / T) hq 3
        norm_num at hh
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by
        apply (le_div_iff₀ hroot).mpr
        have heq : (a / Real.sqrt R * 8) * Real.sqrt R = 8 * a := by
          field_simp [hroot.ne']
          <;> ring
        rw [heq]
        linarith
  · have hlarge : T < r := lt_of_not_ge hsmall
    have hr0 : 0 < r := hT.trans hlarge
    have hq : 1 + r / T ≤ 2 * r / T := by
      have hh := (one_lt_div hT).mpr hlarge
      rw [mul_div_assoc]
      linarith
    have hrootT : Real.sqrt R ≤ T ^ 3 := by
      have hRT' : Real.sqrt R ≤ T :=
        (Real.sqrt_le_self_iff.mpr (Or.inr hR)).trans hRT
      have hTsq : 1 ≤ T ^ 2 := one_le_pow₀ hT1
      have hcube : T ≤ T ^ 3 := by
        have hh := mul_le_mul_of_nonneg_left hTsq hT.le
        nlinarith
      exact hRT'.trans hcube
    calc
      _ ≤ (b / r ^ 3) * (1 + r / T) ^ 3 :=
        mul_le_mul_of_nonneg_right (hfar hlarge) hden.le
      _ ≤ (b / r ^ 3) * (2 * r / T) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r / T) hq 3) (by positivity)
      _ = (8 * b) / T ^ 3 := by field_simp [hr0.ne', hT.ne']; ring
      _ ≤ (8 * b) / Real.sqrt R := div_le_div_of_nonneg_left (by positivity) hroot hrootT
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hroot.le

/-- The actual original signed kernel has a cubic longitudinal envelope
at T0=C*(1+H^3/(cPK^2)) and the same transverse quadratic decay. -/
theorem actual_kernel_weighted_bound (B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ c D : ℕ, 0 < c → 0 < D → ∀ k : ℤ,
        RawDyadic.positiveProfile (|(k : ℝ)| / K) ≠ 0 →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ t₁ t₂ : ℝ,
      let R₀ := 1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)
      let T₀ := longitudinalConstant * R₀
      ‖RawDyadic.actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
        (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
        ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          Real.sqrt ((H / (D : ℝ)) * P) / Real.sqrt R₀ *
          (1 + |t₁ / T₀|) ^ (-3 : ℝ) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := by
  obtain ⟨U, C_s, C_f, hC_s, hC_f, hkernel⟩ :=
    RawDyadic.actualMellinKernel_signed_arbitrary_decay 3 2 B
  refine ⟨U, 8 * (4 * C_s + C_f), by positivity, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε t₁ t₂
  dsimp only
  let R₀ := 1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)
  let T₀ := longitudinalConstant * R₀
  have hR : 1 ≤ R₀ := by
    have hh : 0 ≤ H ^ 3 / ((c : ℝ) * P * K ^ 2) := by positivity
    dsimp only [R₀]
    linarith
  have hR0 : 0 < R₀ := zero_lt_one.trans_le hR
  have hRT : R₀ ≤ T₀ := le_mul_of_one_le_left hR0.le longitudinalConstant_one_le
  have hT0 : 0 < T₀ := hR0.trans_le hRT
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B *
    Real.sqrt ((H / (D : ℝ)) * P)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let Z := ‖RawDyadic.actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
    (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
    ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
    ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let d := (1 + |t₁ / 3 + t₂|) ^ 2
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨hnear, hfar⟩ := hkernel X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε t₁ t₂
  have hn : Z * d ≤ (4 * C_s * M) / Real.sqrt R₀ := by
    apply (le_div_iff₀ hd).mp
    convert hnear using 1 <;> dsimp only [Z, d, M, R₀] <;> ring
  have hf : T₀ < |t₁| → Z * d ≤ (C_f * M) / |t₁| ^ 3 := by
    intro ht
    have hthreshold : 6 * Real.exp (3 * YoungTransverse.horizontalRadius 4) * (1 + 2 * Real.pi) * R₀ ≤ T₀ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
    have hh := hfar (hthreshold.trans_lt ht)
    apply (le_div_iff₀ hd).mp
    convert hh using 1 <;> dsimp only [Z, d, M] <;> ring
  have hh := cubic_envelope (by positivity : 0 ≤ 4 * C_s * M) (by positivity : 0 ≤ C_f * M)
    hR hRT (abs_nonneg t₁) hn hf
  have hbound : Z ≤ ((8 * (4 * C_s * M + C_f * M) / Real.sqrt R₀) /
      (1 + |t₁| / T₀) ^ 3) / d := (le_div_iff₀ hd).mpr hh
  apply hbound.trans_eq
  rw [abs_div, abs_of_pos hT0, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  norm_num only [Real.rpow_ofNat]
  dsimp only [Z, M, R₀, T₀, d]
  ring

#print axioms longitudinalConstant
#print axioms longitudinalConstant_one_le
#print axioms actual_kernel_weighted_bound

end EllipticFirstMoment.RawJoint
