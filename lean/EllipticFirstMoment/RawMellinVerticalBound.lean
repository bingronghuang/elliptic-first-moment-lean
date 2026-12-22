import EllipticFirstMoment.DirichletWeightedVertical
import EllipticFirstMoment.DirichletPolynomialUniformMoment
import EllipticFirstMoment.DirichletPolynomialAnalytic
import EllipticFirstMoment.DirichletGaussWeight
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two vertical integrals in the generic raw moment

The transverse weight is an actual integrable function on the real line.
Translation invariance and Fubini give a product-measure majorant. The final
theorem combines the proved finite Dirichlet polynomial moment, Gauss weight
and weighted lifted-cubic L-function moment. Its remaining kernel hypothesis
is a pointwise estimate, not an assumed integral or raw moment estimate.

The construction and decay of the original Mellin kernel, Mellin inversion,
and the contour shift are not proved here. No conclusion about the entire
`raw:periodic` estimate is asserted by this module.

New development draft; not yet compiled or imported into the certified root.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical

namespace RawMellin

noncomputable def transverseWeight (u : ℝ) : ℝ := (1 + |u|) ^ (-2 : ℝ)

theorem transverseWeight_nonneg (u : ℝ) : 0 ≤ transverseWeight u :=
  Real.rpow_nonneg (by positivity) _

theorem continuous_transverseWeight : Continuous transverseWeight :=
  WeightedVertical.continuous_weight (-2)

/-- A fixed bound suffices; no normalization of the transverse integral is
silently inserted. The constant 10 comes from the proved dyadic estimate. -/
theorem transverseWeight_integrable_and_bound :
    Integrable transverseWeight ∧ (∫ u : ℝ, transverseWeight u) ≤ 10 := by
  have hinterval (T : ℝ) (hT : 1 ≤ T) :
      (∫ _t : ℝ in Set.Icc (-T) T, (1 : ℝ)) ≤ 2 * T ^ (1 : ℝ) := by
    have hnonneg : 0 ≤ T - -T := by linarith
    have he : (∫ _t : ℝ in Set.Icc (-T) T, (1 : ℝ)) = 2 * T := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal hnonneg, smul_eq_mul, mul_one]
      ring
    simpa only [Real.rpow_one] using he.le
  have h := WeightedVertical.integrable_weighted_of_interval_bound
    (f := fun _ : ℝ => (1 : ℝ)) continuous_const (fun _ => by norm_num)
    (a := 1) (δ := 1) (B := 2) (by norm_num) (by norm_num) hinterval
  change Integrable (fun u : ℝ => (1 + |u|) ^ (-2 : ℝ)) ∧
    (∫ u : ℝ, (1 + |u|) ^ (-2 : ℝ)) ≤ 10
  norm_num [Real.rpow_neg] at h ⊢
  exact h

theorem transverseWeight_shift_integrable (u : ℝ) :
    Integrable (fun v : ℝ => transverseWeight (u + v)) :=
  transverseWeight_integrable_and_bound.1.comp_add_left u

theorem transverseWeight_shift_integral (u : ℝ) :
    (∫ v : ℝ, transverseWeight (u + v)) = ∫ v : ℝ, transverseWeight v :=
  integral_add_left_eq_self transverseWeight u

/-- Integrability is established before applying Fubini. The shear in the
transverse variable contributes no scale factor. -/
theorem transverse_product_integrable_integral {F : ℝ → ℝ}
    (hF : Continuous F) (hF₀ : ∀ t, 0 ≤ F t) (hFInt : Integrable F) :
    Integrable (fun z : ℝ × ℝ => F z.1 * transverseWeight (z.1 / 3 + z.2))
      (volume.prod volume) ∧
      (∫ z : ℝ × ℝ, F z.1 * transverseWeight (z.1 / 3 + z.2)
        ∂(volume.prod volume)) = (∫ t : ℝ, F t) * ∫ u : ℝ, transverseWeight u := by
  let G : ℝ × ℝ → ℝ := fun z => F z.1 * transverseWeight (z.1 / 3 + z.2)
  have hG : Continuous G := (hF.comp continuous_fst).mul
    (continuous_transverseWeight.comp ((continuous_fst.div_const 3).add continuous_snd))
  have hrow (t : ℝ) : Integrable (fun u : ℝ => G (t, u)) :=
    (transverseWeight_shift_integrable (t / 3)).const_mul (F t)
  have hnormRow (t : ℝ) :
      (∫ u : ℝ, ‖G (t, u)‖) = F t * ∫ u : ℝ, transverseWeight u := by
    have he (u : ℝ) : ‖G (t, u)‖ = F t * transverseWeight (t / 3 + u) := by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (hF₀ t) (transverseWeight_nonneg (t / 3 + u)))]
    simp_rw [he]
    rw [integral_const_mul, transverseWeight_shift_integral]
  have hGInt : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hrow, ?_⟩
    simpa only [hnormRow] using hFInt.mul_const (∫ u : ℝ, transverseWeight u)
  refine ⟨hGInt, ?_⟩
  rw [integral_prod _ hGInt]
  change (∫ t : ℝ, ∫ u : ℝ, F t * transverseWeight (t / 3 + u)) = _
  simp_rw [integral_const_mul, transverseWeight_shift_integral]
  rw [integral_mul_const]

/-- A complex integrand dominated pointwise by the genuine sheared product
is integrable and has an explicit integral bound. -/
theorem integral_le_of_transverse_majorant {F : ℝ → ℝ}
    (hF : Continuous F) (hF₀ : ∀ t, 0 ≤ F t) (hFInt : Integrable F)
    {G : ℝ × ℝ → ℂ} (hG : AEStronglyMeasurable G (volume.prod volume))
    {A : ℝ} (hA : 0 ≤ A)
    (hpoint : ∀ z : ℝ × ℝ,
      ‖G z‖ ≤ A * F z.1 * transverseWeight (z.1 / 3 + z.2)) :
    Integrable G (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ, G z ∂(volume.prod volume)‖ ≤ 10 * A * ∫ t : ℝ, F t := by
  obtain ⟨hprod, hprodIntegral⟩ := transverse_product_integrable_integral hF hF₀ hFInt
  have hmajorant : Integrable
      (fun z : ℝ × ℝ => A * (F z.1 * transverseWeight (z.1 / 3 + z.2)))
      (volume.prod volume) := hprod.const_mul A
  have hpoint' : ∀ z : ℝ × ℝ,
      ‖G z‖ ≤ A * (F z.1 * transverseWeight (z.1 / 3 + z.2)) := by
    intro z
    simpa only [mul_assoc] using hpoint z
  have hGInt : Integrable G (volume.prod volume) :=
    hmajorant.mono' hG (Filter.Eventually.of_forall hpoint')
  refine ⟨hGInt, ?_⟩
  calc
    _ ≤ ∫ z : ℝ × ℝ, A * (F z.1 * transverseWeight (z.1 / 3 + z.2))
        ∂(volume.prod volume) :=
      norm_integral_le_of_norm_le hmajorant (Filter.Eventually.of_forall hpoint')
    _ = A * ((∫ t : ℝ, F t) * ∫ u : ℝ, transverseWeight u) := by
      rw [integral_const_mul, hprodIntegral]
    _ ≤ A * ((∫ t : ℝ, F t) * 10) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left transverseWeight_integrable_and_bound.2
          (integral_nonneg hF₀)) hA
    _ = 10 * A * ∫ t : ℝ, F t := by ring

/-- Finite Cauchy--Schwarz with a uniform bound on the actual scalar weights. -/
theorem norm_sum_weighted_products_le {ι : Type*} (s : Finset ι)
    (w L D : ι → ℂ) {G U : ℝ} (hG : 0 ≤ G)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ G) (hD : (∑ i ∈ s, ‖D i‖ ^ 2) ≤ U) :
    ‖∑ i ∈ s, w i * L i * D i‖ ≤
      G * Real.sqrt (∑ i ∈ s, ‖L i‖ ^ 2) * Real.sqrt U := by
  calc
    _ ≤ ∑ i ∈ s, ‖w i * L i * D i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, G * (‖L i‖ * ‖D i‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw i hi) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = G * ∑ i ∈ s, ‖L i‖ * ‖D i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ G * (Real.sqrt (∑ i ∈ s, ‖L i‖ ^ 2) *
        Real.sqrt (∑ i ∈ s, ‖D i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖L i‖) (fun i => ‖D i‖)) hG
    _ ≤ G * Real.sqrt (∑ i ∈ s, ‖L i‖ ^ 2) * Real.sqrt U := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD)
        (mul_nonneg hG (Real.sqrt_nonneg _))

end RawMellin

/-- The product-measure vertical integral from `raw:one-k-generic`, for a
kernel with the stated pointwise decay. Its constant is independent of all
moduli, coefficients, finite subsets, the kernel and its bound `M`.

The finite polynomial mean square and Gauss estimate are invoked internally.
`DirichletMeanSquareInput` is the remaining external mean-square input.
The pointwise kernel estimate must still be supplied by Mellin analysis. -/
theorem raw_mellin_vertical_bound (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ],
      ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q → ∀ P : ℝ, 1 ≤ P →
      ∀ ns : Finset ℕ, (∀ n ∈ ns, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, (∀ n ∈ ns, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ k) →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      ∀ kernel : ℝ × ℝ → ℂ, AEStronglyMeasurable kernel (volume.prod volume) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : ℝ × ℝ, ‖kernel z‖ ≤ M * (1 + |z.1|) ^ (-1 - 2 * δ) *
        RawMellin.transverseWeight (z.1 / 3 + z.2)) →
      Integrable (fun z : ℝ × ℝ => kernel z * ∑ χ ∈ s,
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
        (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ, kernel z * ∑ χ ∈ s,
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
          dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) z.1 *
          dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
        ∂(volume.prod volume)‖ ≤
        C * M * Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := by
  obtain ⟨C_L, hC_L, hL⟩ := lifted_cube_L_weighted_integral_sqrt_moment hMS c₀ hc₀ hδ
  obtain ⟨C_D, hC_D, hD⟩ := dirichletPolynomial_divisor_moment k
    (show 0 < 2 * δ by linarith)
  obtain ⟨C_G, hC_G, hGauss⟩ := dirichlet_gauss_weight_subpolynomial hδ
  refine ⟨10 * C_G * Real.sqrt C_D * C_L, by positivity, ?_⟩
  intro q ℓ _ _ hq hℓ P hP ns hns a ha s ξ kernel hkernel M hM hkernelBound
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hPpos : 0 < P := by linarith
  let ρ (χ : DirichletCharacter ℂ q) :=
    (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ
  let S : ℝ × ℝ → ℂ := fun z => ∑ χ ∈ s,
    (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)) *
      dirichletCriticalL (ρ χ) z.1 *
      dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)
  let F : ℝ → ℝ := fun t => (1 + |t|) ^ (-1 - 2 * δ) *
    Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) t‖ ^ 2)
  have hF : Continuous F := (WeightedVertical.continuous_weight (-1 - 2 * δ)).mul
    (continuous_finsetSum s (fun χ _ => (dirichletCriticalL_continuous (ρ χ)).norm.pow 2)).sqrt
  have hF₀ (t : ℝ) : 0 ≤ F t :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  have hFInt : Integrable F := (hL q ℓ hq hℓ s ξ).1
  have hFBound : (∫ t : ℝ, F t) ≤ C_L * (q : ℝ) ^ (1 / 2 + δ) :=
    (hL q ℓ hq hℓ s ξ).2
  have hS : Continuous S := by
    apply continuous_finsetSum
    intro χ hχ
    exact (continuous_const.mul
      ((dirichletCriticalL_continuous (ρ χ)).comp continuous_fst)).mul
      ((dirichletPolynomial_vertical_continuous χ a ns (1 / 2)).comp continuous_snd)
  have hDPsquare : P ^ (2 * δ) = (P ^ δ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hPpos.le]
    congr 1
    norm_num <;> ring
  have hDPsqrt : Real.sqrt (C_D * ((q : ℝ) + P) * P ^ (2 * δ)) =
      Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_D.le, hDPsquare,
      Real.sqrt_sq (Real.rpow_nonneg hPpos.le _)]
  have hSbound (z : ℝ × ℝ) : ‖S z‖ ≤
      (C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
        Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) z.1‖ ^ 2) *
        (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ) := by
    have hDsub : (∑ χ ∈ s,
        ‖dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2) ≤
        C_D * ((q : ℝ) + P) * P ^ (2 * δ) := by
      calc
        _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun χ _ _ => sq_nonneg _)
        _ ≤ _ := hD q P hP ns hns a ha _ (by simp)
    have hweight (χ : DirichletCharacter ℂ q) (_ : χ ∈ s) :
        ‖gaussSum χ ZMod.stdAddChar / (q.totient : ℂ)‖ ≤
          C_G * (q : ℝ) ^ (-1 / 2 + δ) := by
      simpa only [norm_div, Complex.norm_natCast] using hGauss q χ
    have h := RawMellin.norm_sum_weighted_products_le s
      (fun χ => gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))
      (fun χ => dirichletCriticalL (ρ χ) z.1)
      (fun χ => dirichletPolynomial χ a ns ((1 / 2 : ℂ) + (z.2 : ℂ) * Complex.I))
      (show 0 ≤ C_G * (q : ℝ) ^ (-1 / 2 + δ) by positivity) hweight hDsub
    simpa only [hDPsqrt] using h
  let A : ℝ := M * (C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
    (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (z : ℝ × ℝ) :
      ‖kernel z * S z‖ ≤ A * F z.1 * RawMellin.transverseWeight (z.1 / 3 + z.2) := by
    calc
      _ = ‖kernel z‖ * ‖S z‖ := norm_mul _ _
      _ ≤ (M * (1 + |z.1|) ^ (-1 - 2 * δ) *
            RawMellin.transverseWeight (z.1 / 3 + z.2)) *
          ((C_G * (q : ℝ) ^ (-1 / 2 + δ)) *
            Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) z.1‖ ^ 2) *
            (Real.sqrt C_D * Real.sqrt ((q : ℝ) + P) * P ^ δ)) :=
        mul_le_mul (hkernelBound z) (hSbound z) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))
            (RawMellin.transverseWeight_nonneg _))
      _ = _ := by dsimp [A, F]; ring
  obtain ⟨hInt, hIntegral⟩ := RawMellin.integral_le_of_transverse_majorant
    hF hF₀ hFInt (hkernel.mul hS.aestronglyMeasurable) hA hpoint
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ 10 * A * ∫ t : ℝ, F t := hIntegral
    _ ≤ 10 * A * (C_L * (q : ℝ) ^ (1 / 2 + δ)) :=
      mul_le_mul_of_nonneg_left hFBound (by positivity)
    _ = (10 * C_G * Real.sqrt C_D * C_L) * M * Real.sqrt ((q : ℝ) + P) *
        ((q : ℝ) ^ (-1 / 2 + δ) * (q : ℝ) ^ (1 / 2 + δ)) * P ^ δ := by
      dsimp [A]
      ring
    _ = _ := by
      rw [← Real.rpow_add hqpos]
      have he : (-1 / 2 + δ) + (1 / 2 + δ) = 2 * δ := by ring
      rw [he]

#print axioms RawMellin.transverseWeight_nonneg
#print axioms RawMellin.continuous_transverseWeight
#print axioms RawMellin.transverseWeight_integrable_and_bound
#print axioms RawMellin.transverseWeight_shift_integrable
#print axioms RawMellin.transverseWeight_shift_integral
#print axioms RawMellin.transverse_product_integrable_integral
#print axioms RawMellin.integral_le_of_transverse_majorant
#print axioms RawMellin.norm_sum_weighted_products_le
#print axioms raw_mellin_vertical_bound

end EllipticFirstMoment
