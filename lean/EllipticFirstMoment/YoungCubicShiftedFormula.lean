import EllipticFirstMoment.YoungCubicNonprincipalContour
import EllipticFirstMoment.YoungCubicDirichletFormula

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The actual nonprincipal lattice sum after shifting the first line

The first line may be any positive real part. We preserve the order
with t₂ outside and t₁ inside. The outer integral is genuinely integrable
because each inner integral equals the corresponding inner integral on
a line to the right of one, where product integrability was proved.
No unproved product integrability on the shifted line is used.

The pure Young kernel input is still an explicit unformalized premise.
New file, awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

theorem youngCubicDirichlet_nonprincipal_row_shift
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ)
    {σ₁ σ₁' : ℝ} (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ ≤ σ₁') (σ₂ u : ℝ) :
    (∫ t : ℝ, ρ.LFunction ((σ₁ : ℂ) + (t : ℂ) * Complex.I) *
      (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q
          ((σ₁ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) =
    ∫ t : ℝ, ρ.LFunction ((σ₁' : ℂ) + (t : ℂ) * Complex.I) *
      (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
        youngCubicMellinKernel F U V q
          ((σ₁' : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) :=
  youngCubic_nonprincipal_contour_shift hYoung hL F hF hsupport hU hV q hq
    ρ hρ hσ₁ hσ₁' σ₂ u (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I))

theorem youngCubicDirichlet_nonprincipal_outer_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ)
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (σ₂ : ℝ) :
    Integrable (fun u : ℝ => ∫ t : ℝ,
      ρ.LFunction ((σ₁ : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I))) := by
  have hright : 1 < max σ₁ 2 := lt_of_lt_of_le (by norm_num) (le_max_right σ₁ 2)
  have hi := youngCubicDirichlet_integrable hYoung hL F hF hsupport hU hV q hq
    ρ χ a ns hright σ₂
  apply hi.integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun u =>
    (youngCubicDirichlet_nonprincipal_row_shift hYoung hL F hF hsupport hU hV q hq
      ρ hρ χ a ns hσ₁ (le_max_left σ₁ 2) σ₂ u).symm)

theorem youngCubicDirichlet_nonprincipal_hasSum_shifted_iterated
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ)
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (σ₂ : ℝ) :
    HasSum (fun n : ℕ => ∑ r ∈ ns,
      ρ (n : ZMod ℓ) * (a r * χ (r : ZMod Q)) *
        youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ)))
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ u : ℝ, ∫ t : ℝ, ρ.LFunction ((σ₁ : ℂ) + (t : ℂ) * Complex.I) *
          (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q
              ((σ₁ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I)))) := by
  have hright : 1 < max σ₁ 2 := lt_of_lt_of_le (by norm_num) (le_max_right σ₁ 2)
  have hi := youngCubicDirichlet_integrable hYoung hL F hF hsupport hU hV q hq
    ρ χ a ns hright σ₂
  have hs := youngCubicDirichlet_hasSum hYoung hL F hF hsupport hU hV q hq
    ρ χ a ns hright σ₂
  have heq :
      (∫ z : ℝ × ℝ, ρ.LFunction (((max σ₁ 2 : ℝ) : ℂ) + (z.1 : ℂ) * Complex.I) *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (z.2 : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            (((max σ₁ 2 : ℝ) : ℂ) + (z.1 : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (z.2 : ℂ) * Complex.I)) ∂(volume.prod volume)) =
      ∫ u : ℝ, ∫ t : ℝ, ρ.LFunction ((σ₁ : ℂ) + (t : ℂ) * Complex.I) *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (u : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t : ℂ) * Complex.I) ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) := by
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u =>
      (youngCubicDirichlet_nonprincipal_row_shift hYoung hL F hF hsupport hU hV q hq
        ρ hρ χ a ns hσ₁ (le_max_left σ₁ 2) σ₂ u).symm)
  rw [heq] at hs
  exact hs

#print axioms youngCubicDirichlet_nonprincipal_row_shift
#print axioms youngCubicDirichlet_nonprincipal_outer_integrable
#print axioms youngCubicDirichlet_nonprincipal_hasSum_shifted_iterated

end EllipticFirstMoment
