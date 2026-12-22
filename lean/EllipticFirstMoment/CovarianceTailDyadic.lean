import EllipticFirstMoment.CovarianceTailPeriodic
import EllipticFirstMoment.CovarianceTailReindex
import EllipticFirstMoment.PolynomialDyadicSummation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Every squarefree length in an actual covariance allocation

The finite allocation blocks have a model-independent majorant obtained
from the actual coefficient bound. This proves absolute summability on
the weighted integer lattice before finite sums are exchanged with tsum.
The same exact dyadic partition and positive geometric sums already used
for polynomial moments then sum all tail lengths. Both original cutoffs
and the actual common covariance coefficients remain in the block.

Only Hasse, ordinary Poisson and the named Dirichlet mean square input
remain as classical parameters. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covarianceAllocatedTailBlock_norm_le_finite_majorant
    (hH : PrimeCubicHasseInput) (a b : ℤ) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) :
    ‖covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z R‖ ≤
      ∑ r ∈ R, ∑ t ∈ r.divisorsAntidiagonal,
        ‖covarianceComplexPairWeight β bcoef d₁ d₂ (z.1 * t.1) (z.2 * t.2)‖ *
          ((z.1 * t.1).divisors.card : ℝ) * (z.2 * t.2).divisors.card := by
  unfold covarianceAllocatedTailBlock
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (covarianceModelPairFactor_abs_le hH a b (z.1 * t.1) (z.2 * t.2) q g)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  · simp only [norm_zero]
    positivity

theorem covarianceAllocatedTailBlock_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ => w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      covarianceAllocatedTailBlock n.1 n.2 N d₁ d₂ q g β bcoef z R) :=
  (schwartz_model_product_norm_summable w A B hA hB _
    (fun n => covarianceAllocatedTailBlock_norm_le_finite_majorant hH
      n.1 n.2 N d₁ d₂ q g β bcoef z R)).of_norm

theorem covarianceAllocatedTailAverage_eq_dyadic
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) :
    covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z R =
      ∑ j ∈ PolynomialDyadic.scales R,
        covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z
          (PolynomialDyadic.support R j) := by
  have he (n : ℤ × ℤ) : covarianceAllocatedTailBlock n.1 n.2 N d₁ d₂ q g β bcoef z R =
      ∑ j ∈ PolynomialDyadic.scales R,
        covarianceAllocatedTailBlock n.1 n.2 N d₁ d₂ q g β bcoef z
          (PolynomialDyadic.support R j) := PolynomialDyadic.sum_eq_sum_scales R _
  have hw (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          covarianceAllocatedTailBlock n.1 n.2 N d₁ d₂ q g β bcoef z R =
        ∑ j ∈ PolynomialDyadic.scales R,
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            covarianceAllocatedTailBlock n.1 n.2 N d₁ d₂ q g β bcoef z
              (PolynomialDyadic.support R j) := by rw [he, Finset.mul_sum]
  unfold covarianceAllocatedTailAverage
  simp_rw [hw]
  rw [Summable.tsum_finsetSum (fun j _ => covarianceAllocatedTailBlock_lattice_summable
    hH w A B hA hB N d₁ d₂ q g β bcoef z (PolynomialDyadic.support R j)), Finset.sum_div] <;> rfl

/-- The original allocation averaged over the whole finite tail support,
with the same six terms at its largest allowed length. -/
theorem covarianceAllocatedTailAverage_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B L : ℝ, 1 ≤ A → 1 ≤ B → 0 < L →
      ∀ ell h q g N d₁ d₂ : ℕ, Squarefree ell → ell.Coprime 6 →
      Squarefree q → Squarefree g → (∀ p ∈ q.primeFactors, 3 < p) →
      (∀ p ∈ g.primeFactors, 3 < p) → q ∣ ell → g ∣ ell → squarefreePart h ∣ ell →
      ∀ z : ℕ × ℕ, z ∈ h.divisorsAntidiagonal → ∀ β bcoef : ℕ → ℂ,
      ‖bcoef d₁‖ ≤ 1 → ‖bcoef d₂‖ ≤ 1 → (∀ n, ‖β n‖ ≤ 1) →
      ∀ R : Finset ℕ,
      (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ ell.Coprime r) →
      (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := covarianceHeadPeriod ell (powerfulPart h)
      ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z R‖ ≤
        C * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * ((c : ℝ) * L * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := covarianceAllocatedTailAverage_dyadic_bound poisson hMS hH hε
  obtain ⟨D, hD, hsum⟩ := PolynomialDyadic.weighted_sixTerms_sum_bound
  refine ⟨S, C₀ * D, mul_pos hC₀ hD, ?_⟩
  intro w A B L hA hB hL ell h q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell hhead
    z hz β bcoef hb₁ hb₂ hβ R hR hRL
  dsimp only
  let c := covarianceHeadPeriod ell (powerfulPart h)
  let K : ℝ := C₀ * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
    (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hell : 0 < ell := Nat.pos_of_ne_zero hellsf.ne_zero
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (covarianceHeadPeriod_pos hell _)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ (j : ℕ) (hj : j ∈ PolynomialDyadic.scales R) : (2 : ℝ) ^ j ≤ L :=
    PolynomialDyadic.scale_le_of_mem R (fun r hr => (hR r hr).1) hRL hj
  have hpoint (j : ℕ) :
      ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z
        (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
    hblock w A B ((2 : ℝ) ^ j) hA hB (by positivity)
      ell h q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell hhead z hz β bcoef hb₁ hb₂ hβ
      (PolynomialDyadic.support R j)
      (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [covarianceAllocatedTailAverage_eq_dyadic hH w A B hApos hBpos N d₁ d₂ q g β bcoef z R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z
          (PolynomialDyadic.support R j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (D * ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L) :=
      mul_le_mul_of_nonneg_left
        (hsum ε hε.le c A B L hc hApos hBpos hL (PolynomialDyadic.scales R) hJ) hK
    _ = _ := by dsimp only [K, c]; ring

theorem covarianceTailIndices_length (ell K : ℕ) {h : ℕ} (hh : 0 < h)
    {r : ℕ} (hr : r ∈ covarianceTailIndices ell K h) : (r : ℝ) ≤ (K : ℝ) / (h : ℝ) := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hh)).mpr
  have hcut := (covarianceTailIndices_spec hr).2.2.2.2.2.1
  have hcast : (h : ℝ) * (r : ℝ) ≤ K := by exact_mod_cast hcut
  simpa only [mul_comm] using hcast

theorem covarianceTailIndices_eq_empty_of_not_head {ell K h : ℕ}
    (hhead : ¬ squarefreePart h ∣ ell) : covarianceTailIndices ell K h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact hhead (covarianceTailIndices_spec hr).2.2.2.2.2.2

/-- The original nonhead pair sum is now a finite sum of actual lattice
averages, justified by absolute summability before reordering. -/
theorem covariance_tail_pair_average_eq_allocated
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (N ell d₁ d₂ q g : ℕ) (β bcoef : ℕ → ℂ) :
    (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if ¬ squarefreePart (m * n) ∣ ell then
          covarianceComplexPairWeight β bcoef d₁ d₂ m n *
            (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) else 0)) / ((A * B : ℝ) : ℂ) =
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h ∣ ell),
        ∑ z ∈ h.divisorsAntidiagonal,
          covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z
            (covarianceTailIndices ell (N ^ 2) h) := by
  let R := covarianceTailIndices ell (N ^ 2)
  have he (v : ℤ × ℤ) :
      w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if ¬ squarefreePart (m * n) ∣ ell then
            covarianceComplexPairWeight β bcoef d₁ d₂ m n *
              (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) else 0) =
        ∑ h ∈ Finset.Icc 1 (N ^ 2), ∑ z ∈ h.divisorsAntidiagonal,
          w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
            covarianceAllocatedTailBlock v.1 v.2 N d₁ d₂ q g β bcoef z (R h) := by
    rw [covariance_tail_pair_sum_eq_allocated, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.mul_sum]
  have hs (h : ℕ) (z : ℕ × ℕ) := covarianceAllocatedTailBlock_lattice_summable
    hH w A B hA hB N d₁ d₂ q g β bcoef z (R h)
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ => summable_sum (fun z _ => hs h z)), Finset.sum_div,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Summable.tsum_finsetSum (fun z _ => hs h z), Finset.sum_div]
  by_cases hhead : squarefreePart h ∣ ell
  · rw [if_pos hhead]
    rfl
  · rw [if_neg hhead]
    have hR : R h = ∅ := covarianceTailIndices_eq_empty_of_not_head hhead
    simp only [hR, covarianceAllocatedTailBlock, Finset.sum_empty, mul_zero, tsum_zero,
      zero_div, Finset.sum_const_zero]

#print axioms covarianceAllocatedTailBlock_norm_le_finite_majorant
#print axioms covarianceAllocatedTailBlock_lattice_summable
#print axioms covarianceAllocatedTailAverage_eq_dyadic
#print axioms covarianceAllocatedTailAverage_all_lengths_bound
#print axioms covarianceTailIndices_length
#print axioms covarianceTailIndices_eq_empty_of_not_head
#print axioms covariance_tail_pair_average_eq_allocated

end EllipticFirstMoment
