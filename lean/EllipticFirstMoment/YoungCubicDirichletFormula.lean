import EllipticFirstMoment.YoungCubicMellinInversion
import EllipticFirstMoment.MellinDirichletInterchange

set_option autoImplicit false

/-!
# The actual initial L-function / finite polynomial Mellin formula

The cubic amplitude is reconstructed at each natural lattice point by
the proved double inversion formula. Its values on either zero axis
vanish by its positive support, matching mathlib's LSeries.term at zero.
Finite summation in r and absolute summation in z then give the initial
Mellin formula with one genuine Dirichlet L-function and the original
finite r polynomial. The first line is strictly to the right of one.

No line shifting, nonprincipal cancellation or raw periodic estimate is
assumed here. This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

theorem youngCubicAmplitude_zero_left {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (v : ℝ) :
    youngCubicAmplitude F U V q (0, v) = 0 := by
  by_contra hne
  have h := youngCubicAmplitude_support hU hV hsupport q hne
  exact (not_le_of_gt (div_pos hU hL)) h.1.1

theorem youngCubicAmplitude_zero_right {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (u : ℝ) :
    youngCubicAmplitude F U V q (u, 0) = 0 := by
  by_contra hne
  have h := youngCubicAmplitude_support hU hV hsupport q hne
  exact (not_le_of_gt (div_pos hV hL)) h.2.1

theorem youngCubicMellin_coefficient_inverse
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (a b : ℕ → ℂ) (n r : ℕ) (σ₁ σ₂ : ℝ) :
    a n * b r * youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ)) =
      ((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t : ℝ × ℝ,
          (LSeries.term a ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
            LSeries.term b ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) r) *
              youngCubicMellinKernel F U V q
                ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
                ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) ∂(volume.prod volume)) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, youngCubicAmplitude_zero_left hLpos hU hV hsupport,
      LSeries.term_zero, mul_zero, zero_mul, integral_zero, smul_zero]
  by_cases hr : r = 0
  · subst r
    simp only [Nat.cast_zero, youngCubicAmplitude_zero_right hLpos hU hV hsupport,
      LSeries.term_zero, mul_zero, zero_mul, integral_zero, smul_zero]
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [← youngCubicMellinKernel_double_inverse hYoung hL F hF hsupport
    hU hV q hq σ₁ σ₂ hnR hrR]
  simp only [RCLike.real_smul_eq_coe_mul]
  simp_rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hr,
    Complex.cpow_neg, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

theorem youngCubicMellin_finite_coefficient_inverse
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q : ℕ} (χ : DirichletCharacter ℂ Q) (b a : ℕ → ℂ) (ns : Finset ℕ)
    (n : ℕ) (σ₁ σ₂ : ℝ) :
    (∑ r ∈ ns, b n * (a r * χ (r : ZMod Q)) *
      youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ))) =
      ((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t : ℝ × ℝ,
          LSeries.term b ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
            (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) *
              youngCubicMellinKernel F U V q
                ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
                ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) ∂(volume.prod volume)) := by
  have hK := youngCubicMellinKernel_integrable hYoung hL F hF hsupport hU hV q hq σ₁ σ₂
  have hsum : (∫ t : ℝ × ℝ,
      LSeries.term b ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) ∂(volume.prod volume)) =
      ∑ r ∈ ns, ∫ t : ℝ × ℝ,
        (LSeries.term b ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
          LSeries.term (fun m => a m * χ (m : ZMod Q))
            ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) r) *
              youngCubicMellinKernel F U V q
                ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
                ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) ∂(volume.prod volume) := by
    simp_rw [dirichletPolynomial, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    exact integral_finsetSum ns (fun r _ =>
      lSeriesTerm_pair_kernel_integrable b (fun m => a m * χ (m : ZMod Q))
        n r σ₁ σ₂ hK)
  rw [hsum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact youngCubicMellin_coefficient_inverse hYoung hL F hF hsupport hU hV q hq
    b (fun m => a m * χ (m : ZMod Q)) n r σ₁ σ₂

/-- The initial Mellin representation used before moving the z line.
The natural level of rho and the level of the finite polynomial can differ. -/
theorem youngCubicDirichlet_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) {σ₁ : ℝ} (hσ₁ : 1 < σ₁) (σ₂ : ℝ) :
    Integrable (fun t : ℝ × ℝ =>
      ρ.LFunction ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I))) (volume.prod volume) :=
  dirichletLFunction_kernel_integrable ρ hσ₁
    (dirichletPolynomial_kernel_integrable χ a ns σ₂
      (youngCubicMellinKernel_integrable hYoung hL F hF hsupport hU hV q hq σ₁ σ₂))

theorem youngCubicDirichlet_hasSum
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) {σ₁ : ℝ} (hσ₁ : 1 < σ₁) (σ₂ : ℝ) :
    HasSum (fun n : ℕ => ∑ r ∈ ns,
      ρ (n : ZMod ℓ) * (a r * χ (r : ZMod Q)) *
        youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ)))
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t : ℝ × ℝ, ρ.LFunction ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) *
          (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) *
            youngCubicMellinKernel F U V q
              ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) ∂(volume.prod volume))) := by
  have hK := youngCubicMellinKernel_integrable hYoung hL F hF hsupport hU hV q hq σ₁ σ₂
  have hs := dirichletLFunction_polynomial_kernel_hasSum ρ χ a ns hσ₁ σ₂ hK
  have heq : (fun n : ℕ => ∑ r ∈ ns,
      ρ (n : ZMod ℓ) * (a r * χ (r : ZMod Q)) *
        youngCubicAmplitude F U V q ((n : ℝ), (r : ℝ))) =
      (fun n : ℕ => ((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t : ℝ × ℝ,
          LSeries.term (fun m : ℕ => ρ (m : ZMod ℓ))
            ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
              (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) *
                youngCubicMellinKernel F U V q
                  ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
                  ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) ∂(volume.prod volume))) := by
    funext n
    exact youngCubicMellin_finite_coefficient_inverse hYoung hL F hF hsupport
      hU hV q hq χ (fun m : ℕ => ρ (m : ZMod ℓ)) a ns n σ₁ σ₂
  rw [heq]
  exact hs.const_smul ((1 / (2 * Real.pi)) ^ 2 : ℝ)

#print axioms youngCubicAmplitude_zero_left
#print axioms youngCubicAmplitude_zero_right
#print axioms youngCubicMellin_coefficient_inverse
#print axioms youngCubicMellin_finite_coefficient_inverse
#print axioms youngCubicDirichlet_integrable
#print axioms youngCubicDirichlet_hasSum

end EllipticFirstMoment
