import EllipticFirstMoment.RawPrincipalCommonPolynomial
import EllipticFirstMoment.RawPrincipalResidueDecay
import EllipticFirstMoment.PrincipalDirichletResidue
import EllipticFirstMoment.RawPeriodicFourierLattice

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual fixed-Fourier principal-residue sum

The summand retains the original Fourier-character coefficient, both
frequency signs, the actual Mellin kernel, the genuine Dirichlet residue,
and the original coprimality filter. The proof first normalizes the kernel
by its proved envelope, including the zero-envelope case. Its single
factor 1/g0 enters the actual Gauss coefficient, leaving exactly 1/e.

The profile has support (K,4K), so the finite family is split at 2K before
the principal polynomial estimate is applied. The only external estimate
is the named Gallagher ordinary large sieve. Summation in the Fourier
labels, integration in t, and the remaining contour integral are outside
this statement. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- The actual kernel at s1=1 and s2=1/2+it, with the original two signs. -/
noncomputable def rawPrincipalResidueKernel {c : ℕ} [NeZero c]
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (εH : ℤ)
    (t : ℝ) (y : PrincipalGaussFamilyDatum c) (e : ℕ) : ℂ :=
  RawDyadic.actualMellinKernel w X Y (((y.1 : ℕ) : ℝ) / K)
    (εH : ℝ) (if neg then -1 else 1)
    (H / ((cubeDivisorRoot y.2.1.val * e : ℕ) : ℝ)) P
    (rawSignedPhaseDenominator (c * (y.1 : ℕ) ^ 2)
      (cubeDivisorRoot y.2.1.val * e) εH)
    1 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- The literal principal-residue integrand for one original arithmetic
branch. No bounded replacement has yet been made. -/
noncomputable def rawPrincipalResidueBranchTerm {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (εH : ℤ)
    (t : ℝ) (b : ℕ → ℂ) (R : Finset ℕ)
    (y : PrincipalGaussFamilyDatum c) (e : ℕ) : ℂ := by
  letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) :=
    ⟨(divisorQuotient_pos y.2.1).ne'⟩
  let k : ℤ := if neg then -((y.1 : ℕ) : ℤ) else ((y.1 : ℕ) : ℤ)
  exact
    (RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ) *
      (rawOriginalCharacterCoeff G (cubeDivisorRoot y.2.1.val) e
          (cubeDivisorRoot y.2.1.val ^ 3 / y.2.1.val) k y.2.2 ξ ψ *
        ((star (y.2.2 (εH : ZMod (c * (y.1 : ℕ) ^ 2 / y.2.1.val)))) ^ 3 *
          ξ (εH : ZMod d))) *
      ((principalDirichletResidue ((c * (y.1 : ℕ) ^ 2 / y.2.1.val).lcm d) : ℂ) *
        rawPrincipalResidueKernel w X Y H P K neg εH t y e *
        dirichletPolynomial y.2.2 (RawMellin.commonCoefficient b k ψ)
          (R.filter (fun r => r.Coprime (c * (y.1 : ℕ) ^ 2)))
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))

/-- The bounded factor left after extracting the kernel envelope and the
actual Gauss coefficient. The normalization beta still depends on e. -/
noncomputable def rawPrincipalResidueBoundedWeight {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (K : ℝ) (neg : Bool) (εH : ℤ)
    (β : PrincipalGaussFamilyDatum c → ℕ → ℂ)
    (y : PrincipalGaussFamilyDatum c) (e : ℕ) : ℂ :=
  (RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ) *
    unitFourierCoeff
      (signedSampledPeriodicFourier (m := d) G (cubeDivisorRoot y.2.1.val * e)
        (if neg then -((y.1 : ℕ) : ℤ) else ((y.1 : ℕ) : ℤ))) (ξ⁻¹, ψ⁻¹) *
    ξ (εH : ZMod d) *
    RawMellin.signedCharacterWeight y.2.2
      (cubeDivisorRoot y.2.1.val ^ 3 / y.2.1.val) e εH *
    (principalDirichletResidue ((c * (y.1 : ℕ) ^ 2 / y.2.1.val).lcm d) : ℂ) *
    β y e

private theorem rawResidueFourierCoeff_norm_le_one {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (D : ℕ) (k : ℤ) (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c) :
    ‖unitFourierCoeff (signedSampledPeriodicFourier (m := d) G D k) (ξ⁻¹, ψ⁻¹)‖ ≤ 1 := by
  have hterm (u : (ZMod d)ˣ × (ZMod c)ˣ) :
      ‖signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤ 1 := by
    have hF : ‖signedSampledPeriodicFourier G D k u‖ ≤ 1 :=
      normalizedPeriodicFourier_norm_le_one G hG _ _
    have hchar : ‖unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤ 1 := by
      rw [unitCharacterKernel, norm_mul]
      exact (mul_le_mul ((ξ⁻¹).norm_le_one _) ((ψ⁻¹).norm_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    exact (mul_le_mul hF hchar (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hnum :
      ‖∑ u : (ZMod d)ˣ × (ZMod c)ˣ,
        signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤
        ((d.totient * c.totient : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ u : (ZMod d)ˣ × (ZMod c)ˣ,
          ‖signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _u : (ZMod d)ˣ × (ZMod c)ˣ, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => hterm u
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_prod, ZMod.card_units_eq_totient, Nat.cast_mul]
  have hden : (0 : ℝ) < (d.totient * c.totient : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
      (Nat.pos_of_ne_zero (NeZero.ne _)))
  rw [unitFourierCoeff, norm_div, Complex.norm_natCast]
  exact (div_le_one hden).mpr hnum

theorem rawPrincipalResidueBoundedWeight_norm_le_one
    {c d : ℕ} [NeZero c] [NeZero d]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (K : ℝ) (neg : Bool) (εH : ℤ)
    (β : PrincipalGaussFamilyDatum c → ℕ → ℂ)
    (y : PrincipalGaussFamilyDatum c) (e : ℕ) (hβ : ‖β y e‖ ≤ 1) :
    ‖rawPrincipalResidueBoundedWeight G ξ ψ K neg εH β y e‖ ≤ 1 := by
  letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) :=
    ⟨(divisorQuotient_pos y.2.1).ne'⟩
  have hm {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖z * v‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hz hv (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hp : ‖(RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (RawDyadic.positiveProfile_nonneg _)]
    exact RawDyadic.positiveProfile_le_one _
  exact hm (hm (hm (hm (hm hp
    (rawResidueFourierCoeff_norm_le_one G hG _ _ ξ ψ)) (ξ.norm_le_one _))
    (RawMellin.signedCharacterWeight_norm_le _ _ _ _))
    (principalDirichletResidue_norm_le_one _)) hβ

/-- Exact accounting of all original coefficients. In particular g0
appears once inside principalGaussFamilyCoefficient, and e appears once
in the remaining denominator. -/
theorem rawPrincipalResidueBranchTerm_eq
    {c d : ℕ} [NeZero c] [NeZero d] (hc8 : 8 ∣ c)
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (εH : ℤ)
    (t : ℝ) (b : ℕ → ℂ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ Squarefree r ∧ r.Coprime 6)
    (E : ℝ) (β : PrincipalGaussFamilyDatum c → ℕ → ℂ)
    (y : PrincipalGaussFamilyDatum c) (e : ℕ)
    (hkernel : rawPrincipalResidueKernel w X Y H P K neg εH t y e =
      (E : ℂ) / ((cubeDivisorRoot y.2.1.val * e : ℕ) : ℂ) * β y e) :
    rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R y e =
      (E : ℂ) *
        ((principalGaussFamilyCoefficient y *
          rawPrincipalResidueBoundedWeight G ξ ψ K neg εH β y e / (e : ℂ)) *
          dirichletPolynomial
            (principalGaussFamilyCharacter neg
              (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
              (rawPrincipalOddPart_modulus_dvd c hc8) ψ y)
            (rawPrincipalNormalizedCoefficient b) R
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) :=
    ⟨(divisorQuotient_pos y.2.1).ne'⟩
  dsimp only [rawPrincipalResidueBranchTerm]
  rw [RawMellin.originalCharacterCoeff_signed_factorization, hkernel,
    rawPrincipal_signed_common_polynomial_eq c hc8 neg y ψ b R hR]
  simp only [rawPrincipalResidueBoundedWeight, principalGaussFamilyCoefficient,
    divisorGaussCoefficient, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem principalPoleShape_dilate
    (c K P η A : ℝ) (hc : 0 ≤ c) (hK : 0 < K) (hP : 0 ≤ P) (hA : 0 ≤ A) :
    (c * (2 * K)) ^ η * (2 * K) ^ (-1 / 8 : ℝ) *
        Real.sqrt ((2 * c * (2 * K)) ^ 2 + P) * A ≤
      (2 * (2 : ℝ) ^ η) *
        ((c * K) ^ η * K ^ (-1 / 8 : ℝ) * Real.sqrt ((2 * c * K) ^ 2 + P) * A) := by
  have hp : (c * (2 * K)) ^ η = (2 : ℝ) ^ η * (c * K) ^ η := by
    rw [show c * (2 * K) = 2 * (c * K) by ring,
      Real.mul_rpow (by norm_num) (mul_nonneg hc hK.le)]
  have hk : (2 * K) ^ (-1 / 8 : ℝ) ≤ K ^ (-1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hK (by linarith) (by norm_num)
  have hs : Real.sqrt ((2 * c * (2 * K)) ^ 2 + P) ≤
      2 * Real.sqrt ((2 * c * K) ^ 2 + P) := by
    calc
      _ ≤ Real.sqrt (4 * ((2 * c * K) ^ 2 + P)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  rw [hp]
  calc
    _ ≤ ((2 : ℝ) ^ η * (c * K) ^ η) * K ^ (-1 / 8 : ℝ) *
        (2 * Real.sqrt ((2 * c * K) ^ 2 + P)) * A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hk (by positivity)) hs
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private theorem rawResidueKernel_normalization (E : ℝ) (hE : 0 ≤ E)
    (D : ℕ) (hD : 0 < D) (z : ℂ) (hz : ‖z‖ ≤ E / (D : ℝ)) :
    ‖((D : ℂ) * z) / (E : ℂ)‖ ≤ 1 ∧
      z = (E : ℂ) / (D : ℂ) * (((D : ℂ) * z) / (E : ℂ)) := by
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  by_cases hzero : E = 0
  · have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hzero] using hz)
      (norm_nonneg z))
    simp [hzero, hz0]
  · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hzero)
    have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzero
    constructor
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hE]
      apply (div_le_one hEpos).mpr
      calc
        (D : ℝ) * ‖z‖ ≤ (D : ℝ) * (E / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hz hDR.le
        _ = E := by field_simp [hDR.ne']
    · field_simp [hEC, hDC] <;> ring

/-- The fixed-Fourier part of the actual principal-residue integrand.
The seminorm and constant precede all scales, arithmetic data and weights.
The ordinary large sieve is the sole named unproved estimate here. -/
theorem rawPrincipalResidueBranch_sum_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {η : ℝ} (hη : 0 < η)
    (J₁ J₂ B : ℕ) :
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
      ∀ t : ℝ,
      ‖∑ x ∈ S,
        rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          H * Real.sqrt P /
          ((1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) *
          ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
  obtain ⟨U, C_K, hC_K, hkernel⟩ :=
    RawDyadic.actualMellinKernel_signed_principal_residue_product_decay J₁ J₂ B
  obtain ⟨C_LS, hC_LS, hpole⟩ := principalGaussBranch_pole_polynomial_bound hLS hη
  refine ⟨U, (16 : ℝ) ^ J₁ * C_K * C_LS * (1 + 2 * (2 : ℝ) ^ η), by positivity, ?_⟩
  intro X Y hX hY w H P K hH hP hK c d _ _ hc16 hc3 hd
    G hG ξ ψ neg εH hεH S hprofile hprincipal R hR b A hA hb t
  have hc8 : 8 ∣ c := dvd_trans (by norm_num : 8 ∣ 16) hc16
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  let E : ℝ :=
    ((16 : ℝ) ^ J₁ * C_K * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ B) * H * Real.sqrt P /
        ((1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂)
  have hE : 0 ≤ E := by
    have hw := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [E]
    positivity
  let β : PrincipalGaussFamilyDatum c → ℕ → ℂ := fun y e =>
    (((cubeDivisorRoot y.2.1.val * e : ℕ) : ℂ) *
      rawPrincipalResidueKernel w X Y H P K neg εH t y e) / (E : ℂ)
  have hnormal (x : PrincipalGaussBranchDatum c d) (hx : x ∈ S) :
      ‖β x.val.1 x.val.2‖ ≤ 1 ∧
      rawPrincipalResidueKernel w X Y H P K neg εH t x.val.1 x.val.2 =
        (E : ℂ) / ((cubeDivisorRoot x.val.1.2.1.val * x.val.2 : ℕ) : ℂ) *
          β x.val.1 x.val.2 := by
    have he := principalGaussBranchParameter_pos x
    have hg := cubeDivisorRoot_pos x.val.1.2.1.val
    let k : ℤ := if neg then -((x.val.1.1 : ℕ) : ℤ) else ((x.val.1.1 : ℕ) : ℤ)
    have hprofile' : RawDyadic.positiveProfile (|(k : ℝ)| / K) ≠ 0 := by
      cases neg <;> simpa [k,
        abs_of_nonneg (Nat.cast_nonneg (x.val.1.1 : ℕ) : (0 : ℝ) ≤ _)] using
        hprofile x hx
    have hεK : (if neg then (-1 : ℝ) else 1) = 1 ∨
        (if neg then (-1 : ℝ) else 1) = -1 := by cases neg <;> simp
    have hkbound := hkernel X Y (if neg then -1 else 1) hX hY hεK
      w H P K hH hP hK c (cubeDivisorRoot x.val.1.2.1.val) x.val.2 hc hg he
      k hprofile' εH hεH t
    have hkbound' :
        ‖rawPrincipalResidueKernel w X Y H P K neg εH t x.val.1 x.val.2‖ ≤
        ((16 : ℝ) ^ J₁ * C_K * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ B) * H * Real.sqrt P /
          ((cubeDivisorRoot x.val.1.2.1.val : ℝ) * (x.val.2 : ℝ) *
            (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J₁ * (1 + |t|) ^ J₂) := by
      cases neg <;> simpa [rawPrincipalResidueKernel, k,
        abs_of_nonneg (Nat.cast_nonneg (x.val.1.1 : ℕ) : (0 : ℝ) ≤ _)] using hkbound
    have hkbound'' :
        ‖rawPrincipalResidueKernel w X Y H P K neg εH t x.val.1 x.val.2‖ ≤
          E / ((cubeDivisorRoot x.val.1.2.1.val * x.val.2 : ℕ) : ℝ) := by
      calc
        _ ≤ _ := hkbound'
        _ = _ := by
          simp only [E, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
          ring
    exact rawResidueKernel_normalization E hE _ (Nat.mul_pos hg he) _ hkbound''
  have hRgood : ∀ r ∈ R, 0 < r ∧ Squarefree r ∧ r.Coprime 6 := by
    intro r hr
    exact ⟨Nat.cast_pos.mp (hP.trans (hR r hr).1), (hR r hr).2.2⟩
  have hcommon : ∀ r ∈ R, ‖rawPrincipalNormalizedCoefficient b r‖ ≤ A := by
    intro r hr
    rw [rawPrincipalNormalizedCoefficient_norm b
      (hRgood r hr).1 (hRgood r hr).2.1 (hRgood r hr).2.2]
    exact hb r hr
  let F : PrincipalGaussFamilyDatum c → ℕ → ℂ := fun y e =>
    (principalGaussFamilyCoefficient y *
      rawPrincipalResidueBoundedWeight G ξ ψ K neg εH β y e / (e : ℂ)) *
      dirichletPolynomial
        (principalGaussFamilyCharacter neg
          (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
          (rawPrincipalOddPart_modulus_dvd c hc8) ψ y)
        (rawPrincipalNormalizedCoefficient b) R
        ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hweight : ∀ x ∈ S,
      ‖rawPrincipalResidueBoundedWeight G ξ ψ K neg εH β x.val.1 x.val.2‖ ≤ 1 :=
    fun x hx => rawPrincipalResidueBoundedWeight_norm_le_one G hG ξ ψ K neg εH β
      x.val.1 x.val.2 (hnormal x hx).1
  have hexact :
      (∑ x ∈ S,
        rawPrincipalResidueBranchTerm G ξ ψ w X Y H P K neg εH t b R x.val.1 x.val.2) =
        (E : ℂ) * ∑ x ∈ S, F x.val.1 x.val.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact rawPrincipalResidueBranchTerm_eq hc8 G ξ ψ w X Y H P K neg εH t b R
      hRgood E β x.val.1 x.val.2 (hnormal x hx).2
  have hinterval (x : PrincipalGaussBranchDatum c d) (hx : x ∈ S) :
      K < ((x.val.1.1 : ℕ) : ℝ) ∧ ((x.val.1.1 : ℕ) : ℝ) < 4 * K := by
    have hs := RawDyadic.positiveProfile_support (hprofile x hx)
    exact ⟨by simpa only [one_mul] using (lt_div_iff₀ hK).mp hs.1,
      (div_lt_iff₀ hK).mp hs.2⟩
  let M : ℝ → ℝ := fun L =>
    ((c : ℝ) * L) ^ η * L ^ (-1 / 8 : ℝ) *
      Real.sqrt ((2 * (c : ℝ) * L) ^ 2 + P) * A
  have hbound (L : ℝ) (hL : 0 < L) (T : Finset (PrincipalGaussBranchDatum c d))
      (hTS : T ⊆ S)
      (hT : ∀ x ∈ T, L < ((x.val.1.1 : ℕ) : ℝ) ∧ ((x.val.1.1 : ℕ) : ℝ) ≤ 2 * L) :
      ‖∑ x ∈ T, F x.val.1 x.val.2‖ ≤ C_LS * M L := by
    have hh := hpole c d hc16 hc3 hd ξ ψ neg
      (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
      (rawPrincipalOddPart_modulus_dvd c hc8) L P hL hP T hT
      (fun x _ => rawPrincipalOddPart_decomposition c x.val.1.1)
      (fun x hx => hprincipal x (hTS hx)) R
      (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩)
      (rawPrincipalNormalizedCoefficient b) A hA hcommon
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
      (rawPrincipalResidueBoundedWeight G ξ ψ K neg εH β)
      (fun x hx => hweight x (hTS hx))
    simpa only [F, M, mul_assoc] using hh
  let p : PrincipalGaussBranchDatum c d → Prop := fun x =>
    ((x.val.1.1 : ℕ) : ℝ) ≤ 2 * K
  have hfirst : ‖∑ x ∈ S.filter p, F x.val.1 x.val.2‖ ≤ C_LS * M K := by
    apply hbound K hK (S.filter p) (Finset.filter_subset _ _)
    intro x hx
    exact ⟨(hinterval x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hsecond : ‖∑ x ∈ S.filter (fun x => ¬ p x), F x.val.1 x.val.2‖ ≤
      C_LS * M (2 * K) := by
    apply hbound (2 * K) (by positivity) (S.filter (fun x => ¬ p x))
      (Finset.filter_subset _ _)
    intro x hx
    have hi := hinterval x (Finset.mem_filter.mp hx).1
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp hx).2, by linarith [hi.2]⟩
  have hshape : M (2 * K) ≤ (2 * (2 : ℝ) ^ η) * M K :=
    principalPoleShape_dilate (c : ℝ) K P η A (Nat.cast_nonneg _) hK hP.le hA
  have hsum : ‖∑ x ∈ S, F x.val.1 x.val.2‖ ≤
      C_LS * (1 + 2 * (2 : ℝ) ^ η) * M K := by
    rw [← Finset.sum_filter_add_sum_filter_not S p (fun x => F x.val.1 x.val.2)]
    calc
      _ ≤ ‖∑ x ∈ S.filter p, F x.val.1 x.val.2‖ +
          ‖∑ x ∈ S.filter (fun x => ¬ p x), F x.val.1 x.val.2‖ := norm_add_le _ _
      _ ≤ C_LS * M K + C_LS * M (2 * K) := add_le_add hfirst hsecond
      _ ≤ C_LS * M K + C_LS * ((2 * (2 : ℝ) ^ η) * M K) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hshape hC_LS.le)
      _ = _ := by ring
  rw [hexact, norm_mul, Complex.norm_of_nonneg hE]
  calc
    _ ≤ E * (C_LS * (1 + 2 * (2 : ℝ) ^ η) * M K) :=
      mul_le_mul_of_nonneg_left hsum hE
    _ = _ := by dsimp only [E, M]; ring

#print axioms rawPrincipalResidueKernel
#print axioms rawPrincipalResidueBranchTerm
#print axioms rawPrincipalResidueBoundedWeight
#print axioms rawPrincipalResidueBoundedWeight_norm_le_one
#print axioms rawPrincipalResidueBranchTerm_eq
#print axioms rawPrincipalResidueBranch_sum_bound

end EllipticFirstMoment

