import EllipticFirstMoment.PrincipalResidueRapidDecay
import EllipticFirstMoment.RawSignedMellinArbitraryDecay

set_option autoImplicit false

/-!
# Joint principal-residue decay on the actual signed arithmetic branch

The genuine raw amplitude supplies derivatives through exactly J1+J2,
with an independent spatial decay order B. A finite Schwartz seminorm
family and the positive constant are selected before the weight and every
varying scale, sign and arithmetic parameter. The residue-kernel bound is
proved by applying the actual pure-phase and transverse integrations by
parts, without a kernel estimate among the caller's assumptions.

The original signed rational phase has ratio H^3/(c*P*|k|^2). Its profile
has width four, so replacing |k| by K costs the explicit factor 16^J1.
The critical-line scale is (H/D)*sqrt P. At D=g0*e this contributes g0
and e once each in the denominator, while both cancel from the phase
ratio. No Gauss weight or additional g0 factor is introduced here.

This is the analytic envelope (16) of PRINCIPAL_RESIDUE_DECAY_PLAN_031_ZH.
The actual residue-polynomial coefficients, finite arithmetic branch
rearrangement, principal constant and final summed error are not yet
connected by this module. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment.RawDyadic

open MeasureTheory Set
open scoped SchwartzMap ContDiff BigOperators

/-- The real part of the second Mellin variable ranges over a fixed compact
interval. The actual amplitude uses only J1+J2 derivatives, including when
either decay order is zero; all positive U and V are admitted. -/
theorem actualMellinKernel_principal_residue_rapid_decay
    (b₀ b₁ : ℝ) (J₁ J₂ B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ U V : ℝ, 0 < U → 0 < V →
      ∀ q : ℚ, q ≠ 0 → ∀ σ ∈ Icc b₀ b₁, ∀ t : ℝ,
        ‖actualMellinKernel w X Y κ εH εK U V q
            1 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * U * V ^ σ /
              ((1 + U ^ 3 / (V * |(q : ℝ)|)) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨C_K, hC_K, hKernel⟩ :=
    youngCubicMellinKernel_principal_residue_rapid_decay 4 (by norm_num) b₀ b₁ J₁ J₂
  obtain ⟨S, C_A, hC_A, hAmplitude⟩ := amplitude_derivatives_decay (J₁ + J₂) B
  refine ⟨S, C_K * C_A, mul_pos hC_K hC_A, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV q hq σ hσ t
  let M : ℝ := C_A * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ B
  have hM : 0 ≤ M :=
    div_nonneg (mul_nonneg hC_A.le (apply_nonneg _ _)) (by positivity)
  have hderiv : ∀ n : ℕ, n ≤ J₁ + J₂ → ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ n (amplitude w X Y κ εH εK) z‖ ≤ M :=
    hAmplitude X Y κ εH εK hX hY hκ hεH hεK w
  have hb := hKernel (amplitude w X Y κ εH εK)
    (amplitude_contDiff w X Y κ εH εK)
    (amplitude_supportedInPositiveBox_four w X Y κ εH εK)
    M hM hderiv U V hU hV q hq σ hσ t
  calc
    _ ≤ C_K * M * U * V ^ σ /
        ((1 + U ^ 3 / (V * |(q : ℝ)|)) ^ J₁ * (1 + |t|) ^ J₂) := hb
    _ = _ := by dsimp only [M]; ring

/-- The width-four profile costs 16^J for J-fold phase decay. This bound
also covers ratios below one, J=0, and a vanishing numerator. -/
theorem div_pow_le_sixteen_pow_of_sixteenth_le {R₀ R M : ℝ}
    (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M) (hR : R₀ / 16 ≤ R) (J : ℕ) :
    M / (1 + R) ^ J ≤ ((16 : ℝ) ^ J * M) / (1 + R₀) ^ J := by
  have hbase : 1 + R₀ ≤ 16 * (1 + R) := by linarith
  have hpow : (1 + R₀) ^ J / (16 : ℝ) ^ J ≤ (1 + R) ^ J := by
    apply (div_le_iff₀ (by positivity : 0 < (16 : ℝ) ^ J)).mpr
    calc
      _ ≤ (16 * (1 + R)) ^ J := pow_le_pow_left₀ (by positivity) hbase J
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ M / ((1 + R₀) ^ J / (16 : ℝ) ^ J) :=
      div_le_div_of_nonneg_left hM (by positivity) hpow
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- The original signed phase is retained. Its absolute ratio cancels D
exactly, and the actual nonzero profile supplies K < |k| < 4*K. The same
constant and finite seminorm serve both signs and every arithmetic scale. -/
theorem actualMellinKernel_signed_principal_residue_rapid_decay
    (b₀ b₁ : ℝ) (J₁ J₂ B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ c D : ℕ, 0 < c → 0 < D → ∀ k : ℤ,
        positiveProfile (|(k : ℝ)| / K) ≠ 0 →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ σ ∈ Icc b₀ b₁, ∀ t : ℝ,
        ‖actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
            (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
            1 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((16 : ℝ) ^ J₁ * C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * (H / (D : ℝ)) * P ^ σ /
              ((1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨S, C, hC, hKernel⟩ :=
    actualMellinKernel_principal_residue_rapid_decay b₀ b₁ J₁ J₂ B
  refine ⟨S, C, hC, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε σ hσ t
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
  have hDreal : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hU : 0 < H / (D : ℝ) := div_pos hH hDreal
  have hb := hKernel X Y (|(k : ℝ)| / K) (ε : ℝ) εK
    hX hY hκ hεreal hεK w (H / (D : ℝ)) P hU hP
    (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
    (rawSignedPhaseDenominator_ne_zero hQ hD hε) σ hσ t
  have hratio := rawSignedPhaseDenominator_original_ratio hc hD k hk hε H P hP.ne'
  rw [hratio] at hb
  let R₀ : ℝ := H ^ 3 / ((c : ℝ) * P * K ^ 2)
  let R : ℝ := H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hcompare : R₀ / 16 ≤ R ∧ R ≤ R₀ :=
    rawMellinRatio_comparison_of_positiveProfile hH.le hP hK hc k hprofile
  let A : ℝ := (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ B) * (H / (D : ℝ)) * P ^ σ
  have hA : 0 ≤ A := by
    have hp := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [A]
    positivity
  calc
    _ ≤ A / ((1 + R) ^ J₁ * (1 + |t|) ^ J₂) := hb
    _ = A / (1 + R) ^ J₁ / (1 + |t|) ^ J₂ := by rw [div_div]
    _ ≤ ((16 : ℝ) ^ J₁ * A) / (1 + R₀) ^ J₁ / (1 + |t|) ^ J₂ :=
      div_le_div_of_nonneg_right
        (div_pow_le_sixteen_pow_of_sixteenth_le hR₀ hA hcompare.1 J₁) (by positivity)
    _ = _ := by rw [div_div]; dsimp only [A, R₀]; ring

/-- The principal-residue line s2=1/2+it has the exact scale
(H/D)*sqrt P, independently of the phase and frequency decay orders. -/
theorem actualMellinKernel_signed_principal_residue_critical_decay (J₁ J₂ B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ c D : ℕ, 0 < c → 0 < D → ∀ k : ℤ,
        positiveProfile (|(k : ℝ)| / K) ≠ 0 →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ t : ℝ,
        ‖actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
            (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
            1 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((16 : ℝ) ^ J₁ * C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * (H / (D : ℝ)) * Real.sqrt P /
              ((1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨S, C, hC, hKernel⟩ :=
    actualMellinKernel_signed_principal_residue_rapid_decay (1 / 2) (1 / 2) J₁ J₂ B
  refine ⟨S, C, hC, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε t
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Real.sqrt_eq_rpow] using
    hKernel X Y εK hX hY hεK w H P K hH hP hK c D hc hD k hprofile ε hε
      (1 / 2) ⟨le_rfl, le_rfl⟩ t

/-- Substituting the arithmetic product D=g0*e leaves precisely one g0
and one e in the outside denominator. Any subsequent Gauss-weight bound
must account for this existing g0 factor instead of inserting it again. -/
theorem actualMellinKernel_signed_principal_residue_product_decay (J₁ J₂ B : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ c g₀ e : ℕ, 0 < c → 0 < g₀ → 0 < e → ∀ k : ℤ,
        positiveProfile (|(k : ℝ)| / K) ≠ 0 →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ t : ℝ,
        ‖actualMellinKernel w X Y (|(k : ℝ)| / K) (ε : ℝ) εK
            (H / ((g₀ * e : ℕ) : ℝ)) P
            (rawSignedPhaseDenominator (c * k.natAbs ^ 2) (g₀ * e) ε)
            1 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((16 : ℝ) ^ J₁ * C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * H * Real.sqrt P /
              ((g₀ : ℝ) * (e : ℝ) *
                (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) := by
  obtain ⟨S, C, hC, hKernel⟩ :=
    actualMellinKernel_signed_principal_residue_critical_decay J₁ J₂ B
  refine ⟨S, C, hC, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c g₀ e hc hg₀ he k hprofile ε hε t
  have hb := hKernel X Y εK hX hY hεK w H P K hH hP hK
    c (g₀ * e) hc (mul_pos hg₀ he) k hprofile ε hε t
  calc
    _ ≤ ((16 : ℝ) ^ J₁ * C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
        (1 + X + Y) ^ B) * (H / ((g₀ * e : ℕ) : ℝ)) * Real.sqrt P /
          ((1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) := hb
    _ = _ := by
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms actualMellinKernel_principal_residue_rapid_decay
#print axioms div_pow_le_sixteen_pow_of_sixteenth_le
#print axioms actualMellinKernel_signed_principal_residue_rapid_decay
#print axioms actualMellinKernel_signed_principal_residue_critical_decay
#print axioms actualMellinKernel_signed_principal_residue_product_decay

end EllipticFirstMoment.RawDyadic
