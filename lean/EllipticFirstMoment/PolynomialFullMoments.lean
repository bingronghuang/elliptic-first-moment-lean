import EllipticFirstMoment.PolynomialHeadTailAverage
import EllipticFirstMoment.PolynomialFullHeadSummation
import EllipticFirstMoment.PolynomialHeadAverage

set_option autoImplicit false

/-!
# The complete actual polynomial moments at every positive integer length

The exact head/tail identities are combined with the proved actual r=1
averages and all-head nontrivial-tail averages. The period and Rankin
exponents are both eta/4, and the r=1 exponent is eta/2. In particular the
square pays for the product cutoff N^2 before receiving (NAB)^eta.

Only the three named upstream classical inputs remain. No mean bound,
summability assertion or head/tail identity is an additional hypothesis.
The two endpoints apply to arbitrary complex Schwartz weights and actual
coefficient sequences of modulus at most one. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace PolynomialFullMoments

theorem scale_bounds {n A B : ℝ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ n * A * B ∧ n ≤ n * A * B := by
  have hna : n ≤ n * A := le_mul_of_one_le_right (zero_le_one.trans hn) hA
  have hnab : n * A ≤ n * A * B :=
    le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hn) (zero_le_one.trans hA)) hB
  exact ⟨hn.trans (hna.trans hnab), hna.trans hnab⟩

theorem head_power_le {η n A B : ℝ} (hη : 0 ≤ η)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    n ^ (η / 2) ≤ (n * A * B) ^ η := by
  obtain ⟨hQ, hnQ⟩ := scale_bounds hn hA hB
  calc
    _ ≤ (n * A * B) ^ (η / 2) :=
      Real.rpow_le_rpow (zero_le_one.trans hn) hnQ (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

theorem first_tail_power_le {η n A B : ℝ} (hη : 0 ≤ η)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (n * A * B) ^ (η / 4) * n ^ (η / 4) ≤ (n * A * B) ^ η := by
  obtain ⟨hQ, hnQ⟩ := scale_bounds hn hA hB
  have hQpos : 0 < n * A * B := zero_lt_one.trans_le hQ
  calc
    _ ≤ (n * A * B) ^ (η / 4) * (n * A * B) ^ (η / 4) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans hn) hnQ (by positivity)) (by positivity)
    _ = (n * A * B) ^ (η / 2) := by rw [← Real.rpow_add hQpos]; congr 1 <;> ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

theorem square_tail_power_le {η n A B : ℝ} (hη : 0 ≤ η)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (n ^ 2 * A * B) ^ (η / 4) * (n ^ 2) ^ (η / 4) ≤ (n * A * B) ^ η := by
  obtain ⟨hQ, hnQ⟩ := scale_bounds hn hA hB
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hQpos : 0 < n * A * B := zero_lt_one.trans_le hQ
  have hAB : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
  have hAB2 : A * B ≤ (A * B) ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hAB) hAB
  have hfirst : n ^ 2 * A * B ≤ (n * A * B) ^ 2 := by
    calc
      _ = n ^ 2 * (A * B) := by ring
      _ ≤ n ^ 2 * (A * B) ^ 2 := mul_le_mul_of_nonneg_left hAB2 (sq_nonneg n)
      _ = _ := by ring
  have hsecond : n ^ 2 ≤ (n * A * B) ^ 2 := pow_le_pow_left₀ hn0 hnQ 2
  calc
    _ ≤ ((n * A * B) ^ 2) ^ (η / 4) * ((n * A * B) ^ 2) ^ (η / 4) :=
      mul_le_mul
        (Real.rpow_le_rpow (by positivity) hfirst (by positivity))
        (Real.rpow_le_rpow (sq_nonneg n) hsecond (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (sq_pos_of_pos hQpos), ← Real.rpow_natCast_mul hQpos.le]
      norm_num only [Nat.cast_ofNat]
      congr 1 <;> ring

theorem combine_bounds {H C U Q T : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    H * U * Q + C * U * Q * T ≤ (H + C) * U * Q * (1 + T) := by
  have he : 0 ≤ H * U * Q * T + C * U * Q := by positivity
  calc
    _ ≤ H * U * Q + C * U * Q * T + (H * U * Q * T + C * U * Q) :=
      le_add_of_nonneg_right he
    _ = _ := by ring

end PolynomialFullMoments

/-- The complete first polynomial average, with all heads and r=1 included.
The finite seminorm family and constant precede every varying datum. -/
theorem formalPolynomialAverage_moment_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w A B N α‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((N : ℝ) * A * B) ^ η * (1 + PolynomialFullHead.momentTerms A B N) := by
  have hquarter : 0 < η / 4 := by positivity
  obtain ⟨S₁, C₁, hC₁, htail⟩ :=
    formalPolynomialNontrivialTailAverage_bound poisson hMS hH hquarter hquarter
  obtain ⟨H, hHpos, hhead⟩ := formalPolynomialHeadContribution_average_small_power hH (half_pos hη)
  let S : Finset (ℕ × ℕ) := S₁ ∪ Finset.Iic (4, 0)
  refine ⟨S, H + C₁, add_pos hHpos hC₁, ?_⟩
  intro w A B hA hB N hN α hα
  let U : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hU : 0 ≤ U := apply_nonneg _ _
  have hS₁ : (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show S₁ ⊆ S from Finset.subset_union_left)) w
  have hS₀ : ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show Finset.Iic (4, 0) ⊆ S from Finset.subset_union_right)) w
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hN1 : 1 ≤ (N : ℝ) := by
    have hn : 1 ≤ N := hN
    exact_mod_cast hn
  have hheadpow := PolynomialFullMoments.head_power_le hη.le hN1 hA hB
  have htailpow := PolynomialFullMoments.first_tail_power_le hη.le hN1 hA hB
  have hT : 0 ≤ PolynomialFullHead.momentTerms A B N :=
    PolynomialFullHead.momentTerms_nonneg hApos.le hBpos.le (Nat.cast_nonneg N)
  have hh : ‖(∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      formalPolynomialHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ)‖ ≤
        H * U * ((N : ℝ) * A * B) ^ η :=
    (hhead w A B hA hB N hN α hα).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS₀ hHpos.le) hheadpow (by positivity)
        (mul_nonneg hHpos.le hU))
  have ht : ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
      formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h)‖ ≤
        C₁ * U * ((N : ℝ) * A * B) ^ η * PolynomialFullHead.momentTerms A B N := by
    calc
      _ ≤ C₁ * (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((N : ℝ) * A * B) ^ (η / 4) * (N : ℝ) ^ (η / 4) *
            PolynomialFullHead.momentTerms A B N := htail w A B hA hB N hN α hα
      _ = (C₁ * (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          (((N : ℝ) * A * B) ^ (η / 4) * (N : ℝ) ^ (η / 4)) *
            PolynomialFullHead.momentTerms A B N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hS₁ hC₁.le) htailpow (by positivity)
          (mul_nonneg hC₁.le hU)) hT
  rw [formalPolynomialAverage_eq_head_add_nontrivial_averages hH w A B hApos hBpos N α]
  exact (norm_add_le _ _).trans ((add_le_add hh ht).trans
    (PolynomialFullMoments.combine_bounds hHpos.le hC₁.le hU (by positivity) hT))

/-- The complete square average, retaining arbitrary coefficient phases
and the two original cutoffs through its actual expansion. -/
theorem formalPolynomialSquareAverage_moment_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareAverage w A B N α‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((N : ℝ) * A * B) ^ η * (1 + PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ)) := by
  have hquarter : 0 < η / 4 := by positivity
  obtain ⟨S₁, C₁, hC₁, htail⟩ :=
    formalPolynomialSquareNontrivialTailAverage_bound poisson hMS hH hquarter hquarter
  obtain ⟨H, hHpos, hhead⟩ :=
    formalPolynomialSquareHeadContribution_average_small_power hH (half_pos hη)
  let S : Finset (ℕ × ℕ) := S₁ ∪ Finset.Iic (4, 0)
  refine ⟨S, H + C₁, add_pos hHpos hC₁, ?_⟩
  intro w A B hA hB N hN α hα
  let U : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hU : 0 ≤ U := apply_nonneg _ _
  have hS₁ : (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show S₁ ⊆ S from Finset.subset_union_left)) w
  have hS₀ : ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show Finset.Iic (4, 0) ⊆ S from Finset.subset_union_right)) w
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hN1 : 1 ≤ (N : ℝ) := by
    have hn : 1 ≤ N := hN
    exact_mod_cast hn
  have hheadpow := PolynomialFullMoments.head_power_le hη.le hN1 hA hB
  have htailpow : (((N ^ 2 : ℕ) : ℝ) * A * B) ^ (η / 4) *
      ((N ^ 2 : ℕ) : ℝ) ^ (η / 4) ≤ ((N : ℝ) * A * B) ^ η := by
    simpa only [Nat.cast_pow] using PolynomialFullMoments.square_tail_power_le hη.le hN1 hA hB
  have hT : 0 ≤ PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) :=
    PolynomialFullHead.momentTerms_nonneg hApos.le hBpos.le (Nat.cast_nonneg _)
  have hh : ‖(∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      formalPolynomialSquareHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ)‖ ≤
        H * U * ((N : ℝ) * A * B) ^ η :=
    (hhead w A B hA hB N hN α hα).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS₀ hHpos.le) hheadpow (by positivity)
        (mul_nonneg hHpos.le hU))
  have ht : ‖∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
      ∑ z ∈ h.divisorsAntidiagonal,
        formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖ ≤
      C₁ * U * ((N : ℝ) * A * B) ^ η * PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := by
    calc
      _ ≤ C₁ * (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (((N ^ 2 : ℕ) : ℝ) * A * B) ^ (η / 4) * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4) *
            PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := htail w A B hA hB N hN α hα
      _ = (C₁ * (S₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          ((((N ^ 2 : ℕ) : ℝ) * A * B) ^ (η / 4) * ((N ^ 2 : ℕ) : ℝ) ^ (η / 4)) *
            PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hS₁ hC₁.le) htailpow (by positivity)
          (mul_nonneg hC₁.le hU)) hT
  rw [formalPolynomialSquareAverage_eq_head_add_nontrivial_averages hH w A B hApos hBpos N α]
  exact (norm_add_le _ _).trans ((add_le_add hh ht).trans
    (PolynomialFullMoments.combine_bounds hHpos.le hC₁.le hU (by positivity) hT))

#print axioms PolynomialFullMoments.scale_bounds
#print axioms PolynomialFullMoments.head_power_le
#print axioms PolynomialFullMoments.first_tail_power_le
#print axioms PolynomialFullMoments.square_tail_power_le
#print axioms PolynomialFullMoments.combine_bounds
#print axioms formalPolynomialAverage_moment_bound
#print axioms formalPolynomialSquareAverage_moment_bound

end EllipticFirstMoment
