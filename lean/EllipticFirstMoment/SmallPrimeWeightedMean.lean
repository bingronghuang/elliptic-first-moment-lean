import EllipticFirstMoment.CovarianceCoefficientProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! # Weighted absolute first means at the two small primes

The local coefficients are the actual selected-model coefficients, with
the actual kappa mask averaged over `c₀`. For every `theta < 1/2`, their
weighted absolute two-exponent sums have a fixed bound independent of
all finite exponent sets. No Hasse input is needed at 2 and 3.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def smallPrimeWeightedSeriesConstant (θ : ℝ) : ℝ :=
  1 + ∑' n : ℕ, ((n : ℝ) + 1) * ((2 : ℝ) ^ (θ - 1 / 2)) ^ n

noncomputable def smallPrimeFirstLocalAverage (j k : ℕ) : ℝ :=
  (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
    covarianceSmallResiduePair (j, 0) (k, 0) a b) / (covarianceSmallModulus : ℝ) ^ 2

theorem smallPrimeWeightedSeriesConstant_pos (θ : ℝ) : 0 < smallPrimeWeightedSeriesConstant θ := by
  have hn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) * ((2 : ℝ) ^ (θ - 1 / 2)) ^ n :=
    tsum_nonneg (fun n => by positivity)
  unfold smallPrimeWeightedSeriesConstant
  linarith

theorem smallPrimeWeightedMajorant_summable {θ : ℝ} (hθ : θ < 1 / 2) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ((2 : ℝ) ^ (θ - 1 / 2)) ^ n) := by
  let ρ : ℝ := (2 : ℝ) ^ (θ - 1 / 2)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ]
  have h₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have h₂ := (hasSum_geometric_of_lt_one hρ hρ₁).summable
  convert h₁.add h₂ using 1
  ext n
  dsimp only [ρ]
  ring

theorem smallPrimeWeightedMajorant_finite_le {θ : ℝ} (hθ : θ < 1 / 2)
    {p : ℕ} (hp : 2 ≤ p) (S : Finset ℕ) :
    (∑ n ∈ S, ((n : ℝ) + 1) * ((p : ℝ) ^ (θ - 1 / 2)) ^ n) ≤
      smallPrimeWeightedSeriesConstant θ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hratio : (p : ℝ) ^ (θ - 1 / 2) ≤ (2 : ℝ) ^ (θ - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
  have hpoint (n : ℕ) : ((n : ℝ) + 1) * ((p : ℝ) ^ (θ - 1 / 2)) ^ n ≤
      ((n : ℝ) + 1) * ((2 : ℝ) ^ (θ - 1 / 2)) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio n) (by positivity)
  have hsum := (smallPrimeWeightedMajorant_summable hθ).sum_le_tsum S
    (fun n _ => by positivity)
  have hfinite := Finset.sum_le_sum (fun n (_ : n ∈ S) => hpoint n)
  unfold smallPrimeWeightedSeriesConstant
  linarith

theorem covarianceSmallPairCoefficient_first_indices_abs_le (a b : ℤ) (j k : ℕ) :
    |covarianceSmallPairCoefficient a b (j, 0) (k, 0)| ≤
      ((j : ℝ) + 1) * ((k : ℝ) + 1) := by
  have hκ : |(SmallPrime.smallKappa a b : ℝ)| ≤ 1 := by
    unfold SmallPrime.smallKappa
    split_ifs <;> norm_num
  simp only [covarianceSmallPairCoefficient, PowerSeries.coeff_zero_eq_constantCoeff,
    normalizedExtendedLocalSeries_constantCoeff, mul_one, abs_mul]
  calc
    _ = |(SmallPrime.smallKappa a b : ℝ)| *
        (|(normalizedExtendedLocalSeries 2 a b).coeff j| *
          |(normalizedExtendedLocalSeries 3 a b).coeff k|) := by ring
    _ ≤ |(normalizedExtendedLocalSeries 2 a b).coeff j| *
        |(normalizedExtendedLocalSeries 3 a b).coeff k| :=
      (mul_le_mul_of_nonneg_right hκ (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (one_mul _)
    _ ≤ _ := mul_le_mul
      (normalizedExtendedLocalSeries_coeff_abs_le_succ (Or.inl rfl) a b j)
      (normalizedExtendedLocalSeries_coeff_abs_le_succ (Or.inr rfl) a b k)
      (abs_nonneg _) (by positivity)

theorem smallPrimeFirstLocalAverage_abs_le (j k : ℕ) :
    |smallPrimeFirstLocalAverage j k| ≤ ((j : ℝ) + 1) * ((k : ℝ) + 1) := by
  have hc : (0 : ℝ) < covarianceSmallModulus := by norm_num [covarianceSmallModulus]
  rw [smallPrimeFirstLocalAverage, abs_div]
  conv_lhs =>
    arg 2
    rw [abs_of_nonneg (sq_nonneg (covarianceSmallModulus : ℝ))]
  apply (div_le_iff₀ (pow_pos hc 2)).mpr
  calc
    _ ≤ ∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        |covarianceSmallResiduePair (j, 0) (k, 0) a b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _a : ZMod covarianceSmallModulus, ∑ _b : ZMod covarianceSmallModulus,
        ((j : ℝ) + 1) * ((k : ℝ) + 1) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        covarianceSmallPairCoefficient_first_indices_abs_le (a.val : ℤ) (b.val : ℤ) j k))
    _ = _ := by simp [ZMod.card]; ring

theorem smallPrimeFirstLocalAverage_weighted_finite_le {θ : ℝ} (hθ : θ < 1 / 2)
    (S : Finset (ℕ × ℕ)) :
    (∑ e ∈ S, |smallPrimeFirstLocalAverage e.1 e.2| *
      ((2 : ℝ) ^ (θ - 1 / 2)) ^ e.1 * ((3 : ℝ) ^ (θ - 1 / 2)) ^ e.2) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 := by
  let F₂ (j : ℕ) : ℝ := ((j : ℝ) + 1) * ((2 : ℝ) ^ (θ - 1 / 2)) ^ j
  let F₃ (k : ℕ) : ℝ := ((k : ℝ) + 1) * ((3 : ℝ) ^ (θ - 1 / 2)) ^ k
  have h₂ (j : ℕ) : 0 ≤ F₂ j := by dsimp only [F₂]; positivity
  have h₃ (k : ℕ) : 0 ≤ F₃ k := by dsimp only [F₃]; positivity
  have hsub : S ⊆ (S.image Prod.fst).product (S.image Prod.snd) := by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩,
      Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  calc
    _ ≤ ∑ e ∈ S, F₂ e.1 * F₃ e.2 := by
      apply Finset.sum_le_sum
      intro e _
      have h := mul_le_mul_of_nonneg_right (smallPrimeFirstLocalAverage_abs_le e.1 e.2)
        (show 0 ≤ ((2 : ℝ) ^ (θ - 1 / 2)) ^ e.1 *
          ((3 : ℝ) ^ (θ - 1 / 2)) ^ e.2 by positivity)
      dsimp only [F₂, F₃]
      nlinarith
    _ ≤ ∑ e ∈ (S.image Prod.fst).product (S.image Prod.snd), F₂ e.1 * F₃ e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => mul_nonneg (h₂ _) (h₃ _))
    _ = (∑ j ∈ S.image Prod.fst, F₂ j) * ∑ k ∈ S.image Prod.snd, F₃ k := by
      simp only [Finset.product_eq_sprod]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ ≤ smallPrimeWeightedSeriesConstant θ * smallPrimeWeightedSeriesConstant θ :=
      mul_le_mul (smallPrimeWeightedMajorant_finite_le hθ (by decide : 2 ≤ (2 : ℕ)) _)
        (smallPrimeWeightedMajorant_finite_le hθ (by decide : 2 ≤ (3 : ℕ)) _)
        (Finset.sum_nonneg (fun k _ => h₃ k)) (smallPrimeWeightedSeriesConstant_pos θ).le
    _ = _ := (pow_two _).symm

#print axioms smallPrimeWeightedSeriesConstant_pos
#print axioms smallPrimeWeightedMajorant_summable
#print axioms smallPrimeWeightedMajorant_finite_le
#print axioms covarianceSmallPairCoefficient_first_indices_abs_le
#print axioms smallPrimeFirstLocalAverage_abs_le
#print axioms smallPrimeFirstLocalAverage_weighted_finite_le

end EllipticFirstMoment
