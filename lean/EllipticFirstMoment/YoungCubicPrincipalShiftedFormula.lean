import EllipticFirstMoment.YoungCubicPrincipalContour
import EllipticFirstMoment.YoungCubicDirichletFormula

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! # The outer Mellin integral of the actual principal residue

This file corresponds to the principal-residue discussion in the frozen
`long_first.tex`, Section `sec:principal-residues`, beginning with the
residue at `s₁ = 1` and its remaining Mellin integral in the r variable.

The actual residue is integrable in the second Mellin variable: the
kernel section is integrable by the proved compact-kernel estimate, and
the original finite Dirichlet polynomial is bounded on its vertical line.
On a line to the right of one the original two-dimensional integrand is
integrable. Subtracting the integrable residue from its inner integral
therefore proves outer integrability after shifting the first line.
Fubini is used only on the line to the right of one. No product
integrability on the shifted line is assumed.

The final HasSum formula uses the actual lattice amplitude, principal
L-function, original coefficient polynomial, and actual residue kernel.
Its residue factor is `1 / (2π)` in the `dt` normalization. Every kernel
input is supplied by its proved construction.

This establishes the outer-integral identity, not the uniform joint
`(1+R)^(-J) * (1+|t|)^(-J)` residue envelope in the manuscript. The
arithmetic pole-block estimate, positivity of the main constant, and
uniform final error remain separate obligations.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

/-- Integrability of the actual residue, including the original finite
coefficient polynomial. No growth or integrability premise is retained. -/
theorem youngCubic_principal_residue_integrable
    {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ) (σ₂ : ℝ) :
    Integrable (fun u : ℝ => (principalDirichletResidue ℓ : ℂ) *
      (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  have hkernel : Integrable (fun u : ℝ =>
      youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero] using
      youngCubicMellinKernel_right_integrable youngCubicMellinKernelInput_proved
        hL F hF hsupport hU hV q hq 1 σ₂ 0
  have hpoly : Continuous (fun u : ℝ =>
      dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) :=
    dirichletPolynomial_vertical_continuous χ coeff ns (σ₂ : ℂ)
  have hprod := hkernel.bdd_mul hpoly.aestronglyMeasurable
    (Filter.Eventually.of_forall
      (fun u => dirichletPolynomial_norm_vertical_le χ coeff ns σ₂ u))
  exact hprod.const_mul (principalDirichletResidue ℓ : ℂ)

/-- The exact scale of the actual residue integral. On the second
critical line its external norm is `U * sqrt V`, as proved earlier. -/
theorem youngCubic_principal_residue_integral_scale
    (F : ℝ × ℝ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ)
    {Q ℓ : ℕ} (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ) (σ₂ : ℝ) :
    (∫ u : ℝ, (principalDirichletResidue ℓ : ℂ) *
      (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
      ((principalDirichletResidue ℓ : ℂ) * (U : ℂ)) *
        ∫ u : ℝ, (V : ℂ) ^ ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ)))
              ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) := by
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [principal_residue_kernel_scale F hU hV]
  ring

/-- Outer integrability follows from the genuine right-line product
integral and the genuine residue; the shifted product need not be used. -/
theorem youngCubicDirichlet_principal_outer_integrable
    {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (σ₂ : ℝ) :
    Integrable (fun u : ℝ => ∫ t : ℝ,
      (1 : DirichletCharacter ℂ ℓ).LFunction ((α : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((α : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  let row : ℝ → ℝ → ℂ := fun σ u => ∫ t : ℝ,
    (1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q
          ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))
  let residue : ℝ → ℂ := fun u => (principalDirichletResidue ℓ : ℂ) *
    (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
      youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))
  have hi := youngCubicDirichlet_integrable youngCubicMellinKernelInput_proved
    hL F hF hsupport hU hV q hq (1 : DirichletCharacter ℂ ℓ) χ coeff ns
      (σ₁ := 2) (by norm_num) σ₂
  have hright : Integrable (row 2) := hi.integral_prod_right
  have hresidue : Integrable residue :=
    youngCubic_principal_residue_integrable hL F hF hsupport hU hV q hq
      (ℓ := ℓ) χ coeff ns σ₂
  have hrow (u : ℝ) : row 2 u - row α u = 2 * (Real.pi : ℂ) * residue u :=
    youngCubic_principal_contour_shift_proved hL F hF hsupport hU hV q hq
      (ℓ := ℓ) χ coeff ns hα hα₁ (by norm_num : (1 : ℝ) < 2) σ₂ u
  apply (hright.sub (hresidue.const_mul (2 * (Real.pi : ℂ)))).congr
  filter_upwards with u
  change row 2 u - 2 * (Real.pi : ℂ) * residue u = row α u
  linear_combination (hrow u)

/-- Integrating the proved pointwise contour shift is legitimate on
both sides and for the residue. All three integrabilities are derived. -/
theorem youngCubicDirichlet_principal_iterated_shift
    {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ)
    {α β : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (σ₂ : ℝ) :
    (∫ u : ℝ, ∫ t : ℝ,
      (1 : DirichletCharacter ℂ ℓ).LFunction ((β : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((β : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
      (∫ u : ℝ, ∫ t : ℝ,
        (1 : DirichletCharacter ℂ ℓ).LFunction ((α : ℂ) + (t : ℂ) * Complex.I) *
          (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q
              ((α : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) +
        2 * (Real.pi : ℂ) *
          (∫ u : ℝ, (principalDirichletResidue ℓ : ℂ) *
            (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
              youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  let row : ℝ → ℝ → ℂ := fun σ u => ∫ t : ℝ,
    (1 : DirichletCharacter ℂ ℓ).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q
          ((σ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))
  let residue : ℝ → ℂ := fun u => (principalDirichletResidue ℓ : ℂ) *
    (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
      youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))
  have hleft : Integrable (row α) :=
    youngCubicDirichlet_principal_outer_integrable hL F hF hsupport hU hV q hq
      (ℓ := ℓ) χ coeff ns hα hα₁ σ₂
  have hresidue : Integrable residue :=
    youngCubic_principal_residue_integrable hL F hF hsupport hU hV q hq
      (ℓ := ℓ) χ coeff ns σ₂
  have hrow (u : ℝ) : row β u = row α u + 2 * (Real.pi : ℂ) * residue u := by
    have h := youngCubic_principal_contour_shift_proved hL F hF hsupport hU hV q hq
      (ℓ := ℓ) χ coeff ns hα hα₁ hβ σ₂ u
    change row β u - row α u = 2 * (Real.pi : ℂ) * residue u at h
    linear_combination h
  change (∫ u : ℝ, row β u) =
    (∫ u : ℝ, row α u) + 2 * (Real.pi : ℂ) * (∫ u : ℝ, residue u)
  calc
    _ = ∫ u : ℝ, row α u + 2 * (Real.pi : ℂ) * residue u :=
      integral_congr_ae (Filter.Eventually.of_forall hrow)
    _ = (∫ u : ℝ, row α u) + ∫ u : ℝ, 2 * (Real.pi : ℂ) * residue u :=
      integral_add hleft (hresidue.const_mul (2 * (Real.pi : ℂ)))
    _ = _ := by rw [integral_const_mul]

/-- The original principal lattice sum equals the shifted iterated
Mellin integral plus its actual residue integral with factor `1/(2π)`.
There is no abstract kernel or contour premise in this statement. -/
theorem youngCubicDirichlet_principal_hasSum_shifted_iterated
    {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (coeff : ℕ → ℂ) (ns : Finset ℕ)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (σ₂ : ℝ) :
    HasSum (fun n : ℕ => ∑ r ∈ ns,
      (1 : DirichletCharacter ℂ ℓ) (n : ZMod ℓ) * (coeff r * χ (r : ZMod Q)) *
        youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ)))
      ((((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ u : ℝ, ∫ t : ℝ,
          (1 : DirichletCharacter ℂ ℓ).LFunction ((α : ℂ) + (t : ℂ) * Complex.I) *
            (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
              youngCubicMellinKernel F U V q
                ((α : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I)))) +
        ((1 / (2 * Real.pi) : ℝ) •
          (∫ u : ℝ, (principalDirichletResidue ℓ : ℂ) *
            (dirichletPolynomial χ coeff ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
              youngCubicMellinKernel F U V q 1 ((σ₂ : ℂ) + (u : ℂ) * Complex.I))))) := by
  have hi := youngCubicDirichlet_integrable youngCubicMellinKernelInput_proved
    hL F hF hsupport hU hV q hq (1 : DirichletCharacter ℂ ℓ) χ coeff ns
      (σ₁ := 2) (by norm_num) σ₂
  have hs := youngCubicDirichlet_hasSum youngCubicMellinKernelInput_proved
    hL F hF hsupport hU hV q hq (1 : DirichletCharacter ℂ ℓ) χ coeff ns
      (σ₁ := 2) (by norm_num) σ₂
  have hnormal (A B : ℂ) :
      ((1 / (2 * Real.pi)) ^ 2 : ℝ) • (A + 2 * (Real.pi : ℂ) * B) =
        (((1 / (2 * Real.pi)) ^ 2 : ℝ) • A) + ((1 / (2 * Real.pi) : ℝ) • B) := by
    simp only [Complex.real_smul]
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hπ]
    <;> ring
  rw [integral_prod_symm _ hi] at hs
  rw [youngCubicDirichlet_principal_iterated_shift hL F hF hsupport hU hV q hq
    (ℓ := ℓ) χ coeff ns hα hα₁ (by norm_num : (1 : ℝ) < 2) σ₂] at hs
  rw [hnormal] at hs
  exact hs

#print axioms youngCubic_principal_residue_integrable
#print axioms youngCubic_principal_residue_integral_scale
#print axioms youngCubicDirichlet_principal_outer_integrable
#print axioms youngCubicDirichlet_principal_iterated_shift
#print axioms youngCubicDirichlet_principal_hasSum_shifted_iterated

end EllipticFirstMoment
