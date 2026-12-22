import EllipticFirstMoment.DirichletPolynomialAnalytic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# Interchanging an absolutely convergent Dirichlet series and a Mellin integral

Only the first arithmetic coordinate is an infinite Dirichlet series.
The second coordinate stays a finite Dirichlet polynomial. The majorant
for each first-coordinate term has exactly its norm on the real line,
so summability of the integrals of norms is proved before exchanging
the sum with the genuine two-dimensional integral.

The kernel in these general integration lemmas is an actual integrable
function; no moment estimate or Mellin inversion is asserted as an input.
The cubic kernel application is separate. This new file awaits compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory

theorem lSeriesTerm_continuous (a : ℕ → ℂ) (n : ℕ) :
    Continuous (fun s : ℂ => LSeries.term a s n) := by
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div
      (continuous_const_cpow' (Nat.cast_ne_zero.mpr hn))
      (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))

theorem norm_LSeries_term_vertical (a : ℕ → ℂ) (n : ℕ) (σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n‖ =
      ‖LSeries.term a (σ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq]

theorem lSeriesTerm_kernel_integrable (a : ℕ → ℂ) (n : ℕ) (σ : ℝ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    Integrable (fun t : ℝ × ℝ =>
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t)
        (volume.prod volume) := by
  have hm : Continuous (fun t : ℝ × ℝ =>
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n) :=
    (lSeriesTerm_continuous a n).comp (by fun_prop)
  exact hK.bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (norm_LSeries_term_vertical a n σ t.1).le))

theorem lSeriesTerm_kernel_integral_norm (a : ℕ → ℂ) (n : ℕ) (σ : ℝ)
    (K : ℝ × ℝ → ℂ) :
    (∫ t : ℝ × ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t‖
        ∂(volume.prod volume)) =
      ‖LSeries.term a (σ : ℂ) n‖ * ∫ t : ℝ × ℝ, ‖K t‖ ∂(volume.prod volume) := by
  simp_rw [norm_mul, norm_LSeries_term_vertical]
  exact integral_const_mul _ _

theorem lSeriesTerm_pair_kernel_integrable (a b : ℕ → ℂ) (n r : ℕ) (σ₁ σ₂ : ℝ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    Integrable (fun t : ℝ × ℝ =>
      (LSeries.term a ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
        LSeries.term b ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) r) * K t)
          (volume.prod volume) := by
  have hm₁ : Continuous (fun t : ℝ × ℝ =>
      LSeries.term a ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n) :=
    (lSeriesTerm_continuous a n).comp (by fun_prop)
  have hm₂ : Continuous (fun t : ℝ × ℝ =>
      LSeries.term b ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) r) :=
    (lSeriesTerm_continuous b r).comp (by fun_prop)
  exact hK.bdd_mul (hm₁.mul hm₂).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by
      rw [norm_mul, norm_LSeries_term_vertical, norm_LSeries_term_vertical]))

theorem lSeries_kernel_hasSum (a : ℕ → ℂ) {σ : ℝ}
    (ha : LSeriesSummable a (σ : ℂ))
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    HasSum (fun n : ℕ => ∫ t : ℝ × ℝ,
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t
        ∂(volume.prod volume))
      (∫ t : ℝ × ℝ, LSeries a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) * K t
        ∂(volume.prod volume)) := by
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term a (σ : ℂ) n‖) :=
    summable_norm_iff.mpr ha
  have hint : ∀ n : ℕ, Integrable (fun t : ℝ × ℝ =>
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t)
        (volume.prod volume) := fun n => lSeriesTerm_kernel_integrable a n σ hK
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ × ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t‖
        ∂(volume.prod volume)) := by
    simp_rw [lSeriesTerm_kernel_integral_norm]
    exact hnorm.mul_right _
  have hs := hasSum_integral_of_summable_integral_norm hint hsum
  have heq : (fun t : ℝ × ℝ => ∑' n : ℕ,
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t) =
      (fun t : ℝ × ℝ => LSeries a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) * K t) := by
    funext t
    have hline : LSeriesSummable a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) :=
      (LSeriesSummable_iff_of_re_eq_re (by simp)).mp ha
    exact hline.tsum_mul_right (K t)
  rw [heq] at hs
  exact hs

theorem lSeries_kernel_tsum (a : ℕ → ℂ) {σ : ℝ}
    (ha : LSeriesSummable a (σ : ℂ))
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    (∑' n : ℕ, ∫ t : ℝ × ℝ,
      LSeries.term a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t
        ∂(volume.prod volume)) =
      ∫ t : ℝ × ℝ, LSeries a ((σ : ℂ) + (t.1 : ℂ) * Complex.I) * K t
        ∂(volume.prod volume) :=
  (lSeries_kernel_hasSum a ha hK).tsum_eq

theorem dirichletLFunction_kernel_hasSum {q : ℕ} [NeZero q]
    (ρ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    HasSum (fun n : ℕ => ∫ t : ℝ × ℝ,
      LSeries.term (fun m : ℕ => ρ (m : ZMod q))
        ((σ : ℂ) + (t.1 : ℂ) * Complex.I) n * K t ∂(volume.prod volume))
      (∫ t : ℝ × ℝ, ρ.LFunction ((σ : ℂ) + (t.1 : ℂ) * Complex.I) * K t
        ∂(volume.prod volume)) := by
  have ha : LSeriesSummable (fun m : ℕ => ρ (m : ZMod q)) (σ : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_real (fun n _ => ρ.norm_le_one n) hσ
  have hs := lSeries_kernel_hasSum (fun m : ℕ => ρ (m : ZMod q)) ha hK
  convert hs using 1
  apply integral_congr_ae
  filter_upwards with t
  rw [ρ.LFunction_eq_LSeries (by simpa using hσ)]

theorem dirichletLFunction_norm_vertical_le {q : ℕ} [NeZero q]
    (ρ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖ρ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun m : ℕ => ρ (m : ZMod q)) (σ : ℂ) n‖ := by
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have ha : LSeriesSummable (fun m : ℕ => ρ (m : ZMod q))
      ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ρ.norm_le_one n) hs
  rw [ρ.LFunction_eq_LSeries hs]
  change ‖∑' n : ℕ, LSeries.term (fun m : ℕ => ρ (m : ZMod q))
    ((σ : ℂ) + (t : ℂ) * Complex.I) n‖ ≤ _
  simpa only [norm_LSeries_term_vertical] using
    norm_tsum_le_tsum_norm (summable_norm_iff.mpr ha)

theorem dirichletLFunction_kernel_integrable {q : ℕ} [NeZero q]
    (ρ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    Integrable (fun t : ℝ × ℝ =>
      ρ.LFunction ((σ : ℂ) + (t.1 : ℂ) * Complex.I) * K t) (volume.prod volume) := by
  have hcont : Continuous (fun t : ℝ =>
      ρ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro heq
      have hreal := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, Complex.one_re] at hreal
      linarith
    have hvertical : ContinuousAt
        (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) t := by fun_prop
    exact ContinuousAt.comp
      (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (g := fun s : ℂ => ρ.LFunction s) (x := t)
      (ρ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt hvertical
  exact hK.bdd_mul (hcont.comp continuous_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => dirichletLFunction_norm_vertical_le ρ hσ t.1))

theorem dirichletPolynomial_norm_vertical_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (ns : Finset ℕ) (σ t : ℝ) :
    ‖dirichletPolynomial χ a ns ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑ n ∈ ns, ‖LSeries.term (fun m => a m * χ (m : ZMod q)) (σ : ℂ) n‖ := by
  unfold dirichletPolynomial
  calc
    _ ≤ ∑ n ∈ ns,
        ‖LSeries.term (fun m => a m * χ (m : ZMod q))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl (fun n _ => norm_LSeries_term_vertical _ n σ t)

theorem dirichletPolynomial_kernel_integrable {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (ns : Finset ℕ) (σ : ℝ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    Integrable (fun t : ℝ × ℝ =>
      dirichletPolynomial χ a ns ((σ : ℂ) + (t.2 : ℂ) * Complex.I) * K t)
        (volume.prod volume) := by
  have hm : Continuous (fun t : ℝ × ℝ =>
      dirichletPolynomial χ a ns ((σ : ℂ) + (t.2 : ℂ) * Complex.I)) :=
    (dirichletPolynomial_vertical_continuous χ a ns (σ : ℂ)).comp
      (continuous_snd : Continuous (fun t : ℝ × ℝ => t.2))
  exact hK.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun t => dirichletPolynomial_norm_vertical_le χ a ns σ t.2))

/-- The r coordinate is the original finite polynomial, at arbitrary
fixed real part. Only the z line must lie to the right of one here. -/
theorem dirichletLFunction_polynomial_kernel_hasSum {q ℓ : ℕ} [NeZero ℓ]
    (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (ns : Finset ℕ) {σ₁ : ℝ} (hσ₁ : 1 < σ₁) (σ₂ : ℝ)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K (volume.prod volume)) :
    HasSum (fun n : ℕ => ∫ t : ℝ × ℝ,
      LSeries.term (fun m : ℕ => ρ (m : ZMod ℓ))
        ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) n *
          (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) * K t)
            ∂(volume.prod volume))
      (∫ t : ℝ × ℝ, ρ.LFunction ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I) *
        (dirichletPolynomial χ a ns ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) * K t)
          ∂(volume.prod volume)) :=
  dirichletLFunction_kernel_hasSum ρ hσ₁
    (dirichletPolynomial_kernel_integrable χ a ns σ₂ hK)

#print axioms lSeriesTerm_continuous
#print axioms norm_LSeries_term_vertical
#print axioms lSeriesTerm_kernel_integrable
#print axioms lSeriesTerm_kernel_integral_norm
#print axioms lSeriesTerm_pair_kernel_integrable
#print axioms lSeries_kernel_hasSum
#print axioms lSeries_kernel_tsum
#print axioms dirichletLFunction_kernel_hasSum
#print axioms dirichletLFunction_norm_vertical_le
#print axioms dirichletLFunction_kernel_integrable
#print axioms dirichletPolynomial_norm_vertical_le
#print axioms dirichletPolynomial_kernel_integrable
#print axioms dirichletLFunction_polynomial_kernel_hasSum

end EllipticFirstMoment
