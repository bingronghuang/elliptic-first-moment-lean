import EllipticFirstMoment.RawPeriodicBound
import EllipticFirstMoment.HeadSquarefreeReindex

set_option autoImplicit false

/-!
# Actual polynomial blocks with a fixed head

The first block retains its original cutoff and actual formal coefficient
at h*r. The square block retains both original cutoffs, the two allocated
formal coefficients, and the coefficient/conjugate-coefficient phases.
Their exact reductions use the already defined residue weights of the
actual head, whose period has squarefree large-prime part coprime to 6.

The resulting bounds call RawPeriodicBound. They use only its Poisson
and Dirichlet mean-square inputs, together with the explicitly retained
classical Hasse input for the head coefficient bounds. They are fixed-head
dyadic bounds; summing all heads and all r-scales is not asserted here.
Both this source and its new RawPeriodicBound dependency await the
root-controlled compilation, signature check and axiom audit.
-/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical SchwartzMap ComplexConjugate

/-- The original first-polynomial cutoff stays in a model-independent
squarefree coefficient sequence. -/
noncomputable def firstSquarefreeCoefficient (N : ℕ) (α : ℕ → ℂ)
    (h r : ℕ) : ℂ := if h * r ≤ N then α (h * r) else 0

theorem firstSquarefreeCoefficient_norm_le (N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ‖α n‖ ≤ 1) (h r : ℕ) :
    ‖firstSquarefreeCoefficient N α h r‖ ≤ 1 := by
  unfold firstSquarefreeCoefficient
  split_ifs
  · exact hα _
  · simp

noncomputable def formalHeadPolynomialBlock (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) (h : ℕ) (R : Finset ℕ) : ℂ :=
  ∑ r ∈ R, if h * r ≤ N then
    α (h * r) * (formalCoefficient0 a b (h * r) : ℂ) /
      (Real.sqrt (h * r : ℕ) : ℂ) else 0

noncomputable def formalHeadPolynomialAverage (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) (h : ℕ) (R : Finset ℕ) : ℂ :=
  (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
    formalHeadPolynomialBlock n.1 n.2 N α h R) / ((A * B : ℝ) : ℂ)

/-- An exact decomposition of the complete first polynomial into the
actual heads, including r = 1. The product cutoff is unchanged. -/
theorem formalWeightedPolynomial_eq_head_blocks (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    formalWeightedPolynomial a b N α =
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialBlock a b N α h
          ((Finset.Icc 1 N).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
            h.Coprime r ∧ h * r ≤ N)) := by
  unfold formalWeightedPolynomial
  rw [sum_by_actual_head_tail, sum_headTailPairs]
  apply Finset.sum_congr rfl
  intro h hh
  unfold formalHeadPolynomialBlock
  apply Finset.sum_congr rfl
  intro r hr
  have hcut := (Finset.mem_filter.mp hr).2.2.2.2
  simp only [if_pos hcut]

/-- Multiplicativity is used only between the coprime head and tail. -/
theorem formalCoefficient0_head_mul (a b : ℤ) {h r : ℕ} (hc : h.Coprime r) :
    formalCoefficient0 a b (h * r) =
      formalCoefficient0 a b h * formalCoefficientModel a b r := by
  rw [formalCoefficient0,
    (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime hc]
  simp only [formalCoefficient0, mul_assoc]

theorem formalHeadPolynomialBlock_eq_periodic (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) {h : ℕ} (hh : 0 < h) (R : Finset ℕ)
    (hR : ∀ r ∈ R, h.Coprime r) :
    formalHeadPolynomialBlock a b N α h R =
      (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
        formalHeadResidueWeight h (a : ZMod (formalCoefficientPeriodNat h))
          (b : ZMod (formalCoefficientPeriodNat h)) *
            ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
              (formalCoefficientModel a b r : ℂ) / (Real.sqrt r : ℂ) := by
  unfold formalHeadPolynomialBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold firstSquarefreeCoefficient
  by_cases hcut : h * r ≤ N
  · rw [if_pos hcut, if_pos hcut, formalCoefficient0_head_mul a b (hR r hr),
      Complex.ofReal_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg h),
      Complex.ofReal_mul, ← formalHeadResidueWeight_reconstruct hh a b]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [if_neg hcut, zero_mul, zero_div, mul_zero]

theorem formalHeadPolynomialAverage_eq_periodic (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) {h : ℕ} (hh : 0 < h) (R : Finset ℕ)
    (hR : ∀ r ∈ R, h.Coprime r) :
    formalHeadPolynomialAverage w A B N α h R =
      (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
        ((∑' n : ℤ × ℤ,
          formalHeadResidueWeight h (n.1 : ZMod (formalCoefficientPeriodNat h))
            (n.2 : ZMod (formalCoefficientPeriodNat h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) /
                    ((A * B : ℝ) : ℂ)) := by
  have he (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalHeadPolynomialBlock n.1 n.2 N α h R =
        (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
          (formalHeadResidueWeight h (n.1 : ZMod (formalCoefficientPeriodNat h))
            (n.2 : ZMod (formalCoefficientPeriodNat h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) := by
    rw [formalHeadPolynomialBlock_eq_periodic n.1 n.2 N α hh R hR]
    ring
  unfold formalHeadPolynomialAverage
  simp_rw [he]
  rw [tsum_mul_left]
  ring

/-- The first-polynomial block is bounded with one seminorm family and
constant uniform in the head, cutoff and coefficient phases. -/
theorem formalHeadPolynomialAverage_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ h : ℕ, 0 < h → ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := formalCoefficientPeriodNat h
      ‖formalHeadPolynomialAverage w A B N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) *
              (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S, C, hC, hbound⟩ := raw_formal_periodic_bound_fixed_period poisson hMS 0 hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP h hh N α hα R hR hRP
  dsimp only
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime (formalCoefficientPeriodNat h) :=
    fun r hr => ⟨(hR r hr).1, (hR r hr).2.1,
      (formalCoefficientPeriodNat_coprime (hR r hr).2.2.2 (hR r hr).2.2.1).symm⟩
  have hb := hbound w A B P hA hB hP
    (formalCoefficientPeriodNat h) (∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p)
    rfl (formalCoefficientPeriod_high_product_squarefree h)
    (formalCoefficientPeriod_high_product_coprime_six h)
    (formalHeadResidueWeight h) (formalHeadResidueWeight_norm_le_one hH hh)
    R hRfull hRP 1 (by norm_num) (firstSquarefreeCoefficient N α h)
    (fun r _ => by simpa only [pow_zero, mul_one] using firstSquarefreeCoefficient_norm_le N α hα h r)
  have hscalar : ‖((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)‖ =
      (h.divisors.card : ℝ) / Real.sqrt h := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ)),
      abs_of_nonneg (Real.sqrt_nonneg (h : ℝ))]
  rw [formalHeadPolynomialAverage_eq_periodic w A B N α hh R
    (fun r hr => (hR r hr).2.2.2), norm_mul, hscalar]
  have hscale := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (h.divisors.card : ℝ) / Real.sqrt h by positivity)
  exact hscale.trans_eq (by ring)

/-- One actual allocation in the expanded square. Both original cutoffs
are inside the sum, with the two formal coefficients kept separate. -/
noncomputable def formalAllocationPolynomialBlock (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) : ℂ :=
  ∑ r ∈ R, ∑ t ∈ r.divisorsAntidiagonal,
    if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
      α (z.1 * t.1) * conj (α (z.2 * t.2)) *
        ((formalCoefficient0 a b (z.1 * t.1) *
          formalCoefficient0 a b (z.2 * t.2) : ℝ) : ℂ) /
            (Real.sqrt (h * r : ℕ) : ℂ) else 0

noncomputable def formalAllocationPolynomialAverage (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) : ℂ :=
  (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
    formalAllocationPolynomialBlock n.1 n.2 N α h z R) / ((A * B : ℝ) : ℂ)

/-- Exact regrouping of the square into the actual allocation blocks.
The identity includes every head and the r = 1 terms. -/
theorem formalWeightedPolynomial_square_eq_allocation_blocks
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ z ∈ h.divisorsAntidiagonal, formalAllocationPolynomialBlock a b N α h z
          ((Finset.Icc 1 (N ^ 2)).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
            h.Coprime r ∧ h * r ≤ N ^ 2)) := by
  rw [formalWeightedPolynomial_norm_sq_eq_product_sum]
  change (∑ k ∈ Finset.Icc 1 (N ^ 2), formalPolynomialProductBlock a b N α k) = _
  rw [sum_by_actual_head_tail, sum_headTailPairs]
  apply Finset.sum_congr rfl
  intro h hh
  let R : Finset ℕ := (Finset.Icc 1 (N ^ 2)).filter (fun r => Squarefree r ∧
    r.Coprime 6 ∧ h.Coprime r ∧ h * r ≤ N ^ 2)
  change (∑ r ∈ R, formalPolynomialProductBlock a b N α (h * r)) = _
  calc
    _ = ∑ r ∈ R, ∑ z ∈ h.divisorsAntidiagonal, ∑ t ∈ r.divisorsAntidiagonal,
        if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
          α (z.1 * t.1) * conj (α (z.2 * t.2)) *
            ((formalCoefficient0 a b (z.1 * t.1) *
              formalCoefficient0 a b (z.2 * t.2) : ℝ) : ℂ) /
                (Real.sqrt (h * r : ℕ) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hcr : h.Coprime r := (Finset.mem_filter.mp hr).2.2.2.1
      unfold formalPolynomialProductBlock
      rw [sum_divisor_pair_allocation hcr]
    _ = _ := by rw [Finset.sum_comm]; rfl

theorem formalAllocationPolynomialBlock_eq_periodic (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (R : Finset ℕ) (hR : ∀ r ∈ R, Squarefree r ∧ h.Coprime r) :
    formalAllocationPolynomialBlock a b N α h z R =
      ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
        formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
          (b : ZMod (formalCoefficientPeriodNat h)) *
            ∑ r ∈ R, allocatedSquarefreeCoefficient N α z r *
              (formalCoefficientModel a b r : ℂ) / (Real.sqrt r : ℂ) := by
  unfold formalAllocationPolynomialBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold allocatedSquarefreeCoefficient
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hct : t.1.Coprime t.2 := Nat.coprime_of_squarefree_mul
    ((Nat.mem_divisorsAntidiagonal.mp ht).1.symm ▸ (hR r hr).1)
  by_cases hcut : z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
  · rw [ite_eq_left hcut, ite_eq_left ⟨hct, hcut⟩,
      formalCoefficient0_pair_allocation a b (hR r hr).2 (hR r hr).1 hz ht,
      Complex.ofReal_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg h),
      Complex.ofReal_mul, ← formalPairResidueWeight_reconstruct hz a b]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · have hnot : ¬ (t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N) :=
      fun h => hcut h.2
    simp only [ite_eq_right hcut, ite_eq_right hnot, zero_mul, zero_div, mul_zero]

theorem formalAllocationPolynomialAverage_eq_periodic (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (R : Finset ℕ) (hR : ∀ r ∈ R, Squarefree r ∧ h.Coprime r) :
    formalAllocationPolynomialAverage w A B N α h z R =
      ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
        ((∑' n : ℤ × ℤ,
          formalPairResidueWeight h z (n.1 : ZMod (formalCoefficientPeriodNat h))
            (n.2 : ZMod (formalCoefficientPeriodNat h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, allocatedSquarefreeCoefficient N α z r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) /
                    ((A * B : ℝ) : ℂ)) := by
  have he (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalAllocationPolynomialBlock n.1 n.2 N α h z R =
        ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
          (formalPairResidueWeight h z (n.1 : ZMod (formalCoefficientPeriodNat h))
            (n.2 : ZMod (formalCoefficientPeriodNat h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, allocatedSquarefreeCoefficient N α z r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) := by
    rw [formalAllocationPolynomialBlock_eq_periodic n.1 n.2 N α hz R hR]
    ring
  unfold formalAllocationPolynomialAverage
  simp_rw [he]
  rw [tsum_mul_left]
  ring

/-- The square-allocation block uses the actual coefficient sequence
with its divisor bound, including arbitrary phases of modulus at most one. -/
theorem formalAllocationPolynomialAverage_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ h : ℕ, ∀ z : ℕ × ℕ, z ∈ h.divisorsAntidiagonal →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := formalCoefficientPeriodNat h
      ‖formalAllocationPolynomialAverage w A B N α h z R‖ ≤
        C * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) *
              (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S, C, hC, hbound⟩ := raw_formal_periodic_bound_fixed_period poisson hMS 1 hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP h z hz N α hα R hR hRP
  dsimp only
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime (formalCoefficientPeriodNat h) :=
    fun r hr => ⟨(hR r hr).1, (hR r hr).2.1,
      (formalCoefficientPeriodNat_coprime (hR r hr).2.2.2 (hR r hr).2.2.1).symm⟩
  have hb := hbound w A B P hA hB hP
    (formalCoefficientPeriodNat h) (∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p)
    rfl (formalCoefficientPeriod_high_product_squarefree h)
    (formalCoefficientPeriod_high_product_coprime_six h)
    (formalPairResidueWeight h z) (formalPairResidueWeight_norm_le_one hH hz)
    R hRfull hRP 1 (by norm_num) (allocatedSquarefreeCoefficient N α z)
    (fun r _ => by simpa only [pow_one, one_mul] using allocatedSquarefreeCoefficient_norm_le N α hα z r)
  have hscalar : ‖(((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)‖ =
      (h.divisors.card : ℝ) ^ 2 / Real.sqrt h := by
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ)),
      abs_of_nonneg (Real.sqrt_nonneg (h : ℝ))]
  rw [formalAllocationPolynomialAverage_eq_periodic w A B N α hz R
    (fun r hr => ⟨(hR r hr).2.1, (hR r hr).2.2.2⟩), norm_mul, hscalar]
  have hscale := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (h.divisors.card : ℝ) ^ 2 / Real.sqrt h by positivity)
  exact hscale.trans_eq (by ring)

#print axioms firstSquarefreeCoefficient
#print axioms firstSquarefreeCoefficient_norm_le
#print axioms formalHeadPolynomialBlock
#print axioms formalHeadPolynomialAverage
#print axioms formalWeightedPolynomial_eq_head_blocks
#print axioms formalCoefficient0_head_mul
#print axioms formalHeadPolynomialBlock_eq_periodic
#print axioms formalHeadPolynomialAverage_eq_periodic
#print axioms formalHeadPolynomialAverage_bound
#print axioms formalAllocationPolynomialBlock
#print axioms formalAllocationPolynomialAverage
#print axioms formalWeightedPolynomial_square_eq_allocation_blocks
#print axioms formalAllocationPolynomialBlock_eq_periodic
#print axioms formalAllocationPolynomialAverage_eq_periodic
#print axioms formalAllocationPolynomialAverage_bound

end EllipticFirstMoment
