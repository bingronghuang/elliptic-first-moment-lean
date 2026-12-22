import EllipticFirstMoment.CovarianceCoefficientProduct
import EllipticFirstMoment.SmallPrimeCovarianceMass

set_option autoImplicit false

/-! The c₀ block is indexed by the four actual 2- and 3-adic exponents.
The denominator contains precisely their two central Dirichlet weights.
Arbitrary finite four-exponent sets have mass at most 256², before and
after complete averaging. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

noncomputable def covarianceSmallCentralDenominator (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (Real.sqrt 2) ^ (e.1.1 + e.1.2) * (Real.sqrt 3) ^ (e.2.1 + e.2.2)

theorem covarianceSmallCentralDenominator_pos (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    0 < covarianceSmallCentralDenominator e := by
  unfold covarianceSmallCentralDenominator
  positivity

theorem covariance_small_four_index_mass_le (a b : ℤ)
    (E : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    (∑ e ∈ E, |covarianceSmallPairCoefficient a b e.1 e.2| /
      covarianceSmallCentralDenominator e) ≤ 65536 := by
  classical
  let F₂ (e : ℕ × ℕ) : ℝ :=
    |(normalizedExtendedLocalSeries 2 a b).coeff e.1 *
      (normalizedExtendedLocalSeries 2 a b).coeff e.2| / (Real.sqrt 2) ^ (e.1 + e.2)
  let F₃ (e : ℕ × ℕ) : ℝ :=
    |(normalizedExtendedLocalSeries 3 a b).coeff e.1 *
      (normalizedExtendedLocalSeries 3 a b).coeff e.2| / (Real.sqrt 3) ^ (e.1 + e.2)
  have hF₂ (e : ℕ × ℕ) : 0 ≤ F₂ e := by dsimp [F₂]; positivity
  have hF₃ (e : ℕ × ℕ) : 0 ≤ F₃ e := by dsimp [F₃]; positivity
  have hκ : |(SmallPrime.smallKappa a b : ℝ)| ≤ 1 := by
    unfold SmallPrime.smallKappa
    split_ifs <;> norm_num
  have hpoint (e : (ℕ × ℕ) × (ℕ × ℕ)) :
      |covarianceSmallPairCoefficient a b e.1 e.2| / covarianceSmallCentralDenominator e ≤
        F₂ e.1 * F₃ e.2 := by
    have he : |covarianceSmallPairCoefficient a b e.1 e.2| /
        covarianceSmallCentralDenominator e =
          |(SmallPrime.smallKappa a b : ℝ)| * (F₂ e.1 * F₃ e.2) := by
      dsimp [covarianceSmallPairCoefficient, covarianceSmallCentralDenominator, F₂, F₃]
      rw [abs_mul, abs_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hκ (mul_nonneg (hF₂ _) (hF₃ _))).trans_eq (one_mul _)
  have hsub : E ⊆ (E.image Prod.fst).product (E.image Prod.snd) := by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩,
      Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  have hs₂ : (∑ e ∈ E.image Prod.fst, F₂ e) ≤ 256 := by
    simpa only [F₂, normalizedExtendedLocalSeries_coeff, Nat.cast_ofNat] using
      SmallPrime.extended_pair_central_mass_le (p := 2) (Or.inl rfl) a b (E.image Prod.fst)
  have hs₃ : (∑ e ∈ E.image Prod.snd, F₃ e) ≤ 256 := by
    simpa only [F₃, normalizedExtendedLocalSeries_coeff, Nat.cast_ofNat] using
      SmallPrime.extended_pair_central_mass_le (p := 3) (Or.inr rfl) a b (E.image Prod.snd)
  calc
    _ ≤ ∑ e ∈ E, F₂ e.1 * F₃ e.2 := Finset.sum_le_sum (fun e he => hpoint e)
    _ ≤ ∑ e ∈ (E.image Prod.fst).product (E.image Prod.snd), F₂ e.1 * F₃ e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he hnot => mul_nonneg (hF₂ _) (hF₃ _))
    _ = (∑ e ∈ E.image Prod.fst, F₂ e) * ∑ e ∈ E.image Prod.snd, F₃ e := by
      simp only [Finset.product_eq_sprod]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
    _ ≤ 256 * 256 := mul_le_mul hs₂ hs₃ (Finset.sum_nonneg (fun e he => hF₃ e)) (by norm_num)
    _ = _ := by norm_num

theorem covariance_small_complete_four_index_mass_le
    (E : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    (∑ e ∈ E,
      |(∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        covarianceSmallResiduePair e.1 e.2 a b) / (covarianceSmallModulus : ℝ) ^ 2| /
          covarianceSmallCentralDenominator e) ≤ 65536 := by
  have hc : (0 : ℝ) < covarianceSmallModulus := by
    norm_num [covarianceSmallModulus]
  have hpoint (e : (ℕ × ℕ) × (ℕ × ℕ)) :
      |(∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        covarianceSmallResiduePair e.1 e.2 a b) / (covarianceSmallModulus : ℝ) ^ 2| /
          covarianceSmallCentralDenominator e ≤
        (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
          |covarianceSmallResiduePair e.1 e.2 a b| / covarianceSmallCentralDenominator e) /
            (covarianceSmallModulus : ℝ) ^ 2 := by
    have habs : |∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        covarianceSmallResiduePair e.1 e.2 a b| ≤
      ∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        |covarianceSmallResiduePair e.1 e.2 a b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a ha => Finset.abs_sum_le_sum_abs _ _))
    rw [abs_div]
    conv_lhs =>
      arg 1
      arg 2
      rw [abs_of_nonneg (sq_nonneg (covarianceSmallModulus : ℝ))]
    rw [div_div]
    calc
      _ ≤ (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
          |covarianceSmallResiduePair e.1 e.2 a b|) /
            ((covarianceSmallModulus : ℝ) ^ 2 * covarianceSmallCentralDenominator e) :=
        div_le_div_of_nonneg_right habs
          (mul_nonneg (sq_nonneg _) (covarianceSmallCentralDenominator_pos e).le)
      _ = _ := by
        simp_rw [← Finset.sum_div]
        ring
  calc
    _ ≤ ∑ e ∈ E,
        (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
          |covarianceSmallResiduePair e.1 e.2 a b| / covarianceSmallCentralDenominator e) /
            (covarianceSmallModulus : ℝ) ^ 2 := Finset.sum_le_sum (fun e he => hpoint e)
    _ = (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        ∑ e ∈ E, |covarianceSmallResiduePair e.1 e.2 a b| /
          covarianceSmallCentralDenominator e) / (covarianceSmallModulus : ℝ) ^ 2 := by
      rw [← Finset.sum_div, Finset.sum_comm]
      apply congrArg (fun x : ℝ => x / (covarianceSmallModulus : ℝ) ^ 2)
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ ≤ (∑ _a : ZMod covarianceSmallModulus, ∑ _b : ZMod covarianceSmallModulus,
        (65536 : ℝ)) / (covarianceSmallModulus : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact covariance_small_four_index_mass_le (a.val : ℤ) (b.val : ℤ) E
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hc.ne'] <;> ring

#print axioms covarianceSmallCentralDenominator
#print axioms covarianceSmallCentralDenominator_pos
#print axioms covariance_small_four_index_mass_le
#print axioms covariance_small_complete_four_index_mass_le

end EllipticFirstMoment
