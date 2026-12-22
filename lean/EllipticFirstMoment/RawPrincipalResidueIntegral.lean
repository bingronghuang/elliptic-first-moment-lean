import EllipticFirstMoment.RawPrincipalResidueBranchBound
import EllipticFirstMoment.YoungCubicPrincipalShiftedFormula
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Integrating the actual fixed-Fourier principal residue

Every original arithmetic branch is integrable by the already proved
principal-residue theorem for the actual compact Mellin kernel. Thus the
finite arithmetic sum can be interchanged with its t integral.

The original factors P^(-3/2) and 1/(2*pi) are retained explicitly. The
proved fixed-Fourier integrand estimate with t-decay order two is bounded
by the integrable Cauchy kernel. Its integral pi combines with 1/(2*pi),
while P^(-3/2)*sqrt(P)=1/P gives the actual external scale H/P.

This proves the integrated residue bound at a fixed Fourier label and
fixed pair of frequency signs. It does not assert that the original
principal lattice block equals its residue: the shifted double integral,
the original finite-branch reindexing, the Fourier-label sum and the H
sum remain separate. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

/-- Integrability of the literal branch term. Its original Fourier
coefficient is a constant in t and requires no artificial norm bound. -/
theorem rawPrincipalResidueBranchTerm_integrable
    {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (hH : 0 < H) (hP : 0 < P)
    (neg : Bool) (εH : ℤ) (hεH : εH = 1 ∨ εH = -1)
    (b : ℕ → ℂ) (R : Finset ℕ) (x : PrincipalGaussBranchDatum c d) :
    Integrable (fun t : ℝ =>
      rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2) := by
  let y := x.val.1
  let e := x.val.2
  letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) :=
    ⟨(divisorQuotient_pos y.2.1).ne'⟩
  let k : ℤ := if neg then -((y.1 : ℕ) : ℤ) else ((y.1 : ℕ) : ℤ)
  let F := RawDyadic.amplitude w X Y (((y.1 : ℕ) : ℝ) / K)
    (εH : ℝ) (if neg then -1 else 1)
  let D : ℕ := cubeDivisorRoot y.2.1.val * e
  have hD : 0 < D := Nat.mul_pos (cubeDivisorRoot_pos y.2.1.val)
    (principalGaussBranchParameter_pos x)
  have hU : 0 < H / (D : ℝ) := div_pos hH (Nat.cast_pos.mpr hD)
  have hQ : 0 < c * (y.1 : ℕ) ^ 2 :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne c)) (pow_pos y.1.pos 2)
  have hq : rawSignedPhaseDenominator (c * (y.1 : ℕ) ^ 2) D εH ≠ 0 :=
    rawSignedPhaseDenominator_ne_zero hQ hD hεH
  let A₀ : ℂ :=
    (RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ) *
      (rawOriginalCharacterCoeff G (cubeDivisorRoot y.2.1.val) e
        (cubeDivisorRoot y.2.1.val ^ 3 / y.2.1.val) k y.2.2 ξ ψ *
        ((star (y.2.2 (εH : ZMod (c * (y.1 : ℕ) ^ 2 / y.2.1.val)))) ^ 3 *
          ξ (εH : ZMod d)))
  have hi := (youngCubic_principal_residue_integrable (by norm_num : (1 : ℝ) < 4)
    F (RawDyadic.amplitude_contDiff _ _ _ _ _ _)
    (RawDyadic.amplitude_supportedInPositiveBox_four _ _ _ _ _ _)
    hU hP (rawSignedPhaseDenominator (c * (y.1 : ℕ) ^ 2) D εH) hq
    (ℓ := (c * (y.1 : ℕ) ^ 2 / y.2.1.val).lcm d)
    y.2.2 (RawMellin.commonCoefficient b k ψ)
    (R.filter (fun r => r.Coprime (c * (y.1 : ℕ) ^ 2))) (1 / 2)).const_mul A₀
  apply hi.congr
  filter_upwards with t
  dsimp only [A₀, F, D, k, y, e, rawPrincipalResidueBranchTerm,
    rawPrincipalResidueKernel, RawDyadic.actualMellinKernel]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The actual finite sum can be moved through the residue integral;
all branch integrability premises are discharged above. -/
theorem rawPrincipalResidueBranch_integral_sum
    {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (hH : 0 < H) (hP : 0 < P)
    (neg : Bool) (εH : ℤ) (hεH : εH = 1 ∨ εH = -1)
    (b : ℕ → ℂ) (R : Finset ℕ) (S : Finset (PrincipalGaussBranchDatum c d)) :
    (∫ t : ℝ, ∑ x ∈ S,
      rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2) =
      ∑ x ∈ S, ∫ t : ℝ,
        rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2 :=
  integral_finsetSum S (fun x _ =>
    rawPrincipalResidueBranchTerm_integrable G ξ ψ w X Y H P K hH hP neg εH hεH b R x)

/-- The literal fixed-Fourier residue sum, with the two original outside
normalizations. This is a sum of actual branch integrals. -/
noncomputable def rawPrincipalResidueBranchIntegral
    {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (εH : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ) (S : Finset (PrincipalGaussBranchDatum c d)) : ℂ :=
  ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) *
    ∑ x ∈ S, ∫ t : ℝ,
      rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2

/-- The actual integrated fixed-Fourier pole bound. The constant and
finite Schwartz seminorm precede all scales, labels and finite data.
Gallagher's ordinary large sieve is the sole external estimate. -/
theorem rawPrincipalResidueBranchIntegral_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {η : ℝ} (hη : 0 < η)
    (J B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ (c d : ℕ) [NeZero c] [NeZero d], 16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (εH : ℤ), (εH = 1 ∨ εH = -1) →
      ∀ S : Finset (PrincipalGaussBranchDatum c d),
      (∀ x ∈ S, RawDyadic.positiveProfile (((x.val.1.1 : ℕ) : ℝ) / K) ≠ 0) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left
          (c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val) d) x.val.1.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right
            (c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val) d) ξ = 1) →
      ∀ R : Finset ℕ,
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ‖rawPrincipalResidueBranchIntegral G ξ ψ w X Y H P K neg εH b R S‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          (H / P) / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J *
          ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
  obtain ⟨U, C₀, hC₀, hbound⟩ := rawPrincipalResidueBranch_sum_bound hLS hη J 2 B
  refine ⟨U, C₀ / 2, by positivity, ?_⟩
  intro X Y hX hY w H P K hH hP hK c d _ _ hc16 hc3 hd
    G hG ξ ψ neg εH hεH S hprofile hprincipal R hR b A hA hb
  let F : ℝ → ℂ := fun t => ∑ x ∈ S,
    rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2
  let M : ℝ :=
    (C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
      H * Real.sqrt P / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J *
      ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
      Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A
  have hM : 0 ≤ M := by
    have hw := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [M]
    positivity
  have hpoint (t : ℝ) : ‖F t‖ ≤ M * (1 + t ^ 2)⁻¹ := by
    have hh := hbound X Y hX hY w H P K hH hP hK c d hc16 hc3 hd
      G hG ξ ψ neg εH hεH S hprofile hprincipal R hR b A hA hb t
    have hdecay : ‖F t‖ ≤ M / (1 + |t|) ^ 2 := by
      calc
        _ ≤ _ := hh
        _ = _ := by
          dsimp only [M]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    have hsquare : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t]
    calc
      _ ≤ M / (1 + |t|) ^ 2 := hdecay
      _ ≤ M / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left hM (by positivity) hsquare
      _ = _ := div_eq_mul_inv _ _
  have hintegral : ‖∫ t : ℝ, F t‖ ≤ M * Real.pi := by
    calc
      _ ≤ ∫ t : ℝ, M * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul M)
          (Filter.Eventually.of_forall hpoint)
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have houtside : 0 ≤ P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) := by positivity
  have hscale : P ^ (-(3 / 2 : ℝ)) * Real.sqrt P = P⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP]
    rw [show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hpi : (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi)) * (M * Real.pi) =
      (P ^ (-(3 / 2 : ℝ)) * M) / 2 := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [rawPrincipalResidueBranchIntegral,
    ← rawPrincipalResidueBranch_integral_sum G ξ ψ w X Y H P K hH hP neg εH hεH b R S,
    norm_mul, Complex.norm_of_nonneg houtside]
  calc
    _ ≤ (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi)) * (M * Real.pi) :=
      mul_le_mul_of_nonneg_left hintegral houtside
    _ = (P ^ (-(3 / 2 : ℝ)) * M) / 2 := hpi
    _ = ((C₀ / 2) * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ B) *
        (H * (P ^ (-(3 / 2 : ℝ)) * Real.sqrt P)) /
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J *
        ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
        Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
      dsimp only [M]
      ring
    _ = _ := by rw [hscale]; simp only [div_eq_mul_inv]

#print axioms rawPrincipalResidueBranchTerm_integrable
#print axioms rawPrincipalResidueBranch_integral_sum
#print axioms rawPrincipalResidueBranchIntegral
#print axioms rawPrincipalResidueBranchIntegral_bound

end EllipticFirstMoment
