import EllipticFirstMoment.LongTwistSupport

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The fallback estimate with the actual twisting mask

The same residue weight, original cutoff and exact Jacobi support used
in the long estimate are inserted into the proved six-term periodic
bound. The squarefree tail scales are summed with their exact partition.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem twistGoodHeadAverage_fallback_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ d h : ℕ, Squarefree d → d.Coprime 6 → d.Coprime h → 0 < h →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ d.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := twistGoodHeadPeriod d h
      ‖twistGoodHeadAverage w A B d N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε * PolynomialDyadic.sixTerms c A B P := by
  obtain ⟨U, C, hC, hbound⟩ := raw_formal_periodic_bound_fixed_period poisson hMS 0 hε
  refine ⟨U, C, hC, ?_⟩
  intro w A B P hA hB hP d h hd hd6 hdh hh N α hα R hR hRP
  dsimp only
  letI : NeZero d := ⟨hd.ne_zero⟩
  obtain ⟨c₁, hc, hc₁, hcop, hsf⟩ := twistGoodHeadPeriod_shape hd hd6 hdh
  have hc₁6 : c₁.Coprime 6 :=
    (hcop.of_dvd_left (by norm_num : (6 : ℕ) ∣ 2 ^ 7 * 3 ^ 7)).symm
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime (twistGoodHeadPeriod d h) := by
    intro r hr
    refine ⟨(hR r hr).1, (hR r hr).2.1, ?_⟩
    exact ((hR r hr).2.2.2.2.mul_left
      (formalCoefficientPeriodNat_coprime (hR r hr).2.2.2.1 (hR r hr).2.2.1)).symm
  have hb := hbound w A B P hA hB hP (twistGoodHeadPeriod d h) c₁ hc hsf hc₁6
    (twistGoodHeadResidueWeight d h) (twistGoodHeadResidueWeight_norm_le_one hH d hh)
    R hRfull hRP 1 (by norm_num) (firstSquarefreeCoefficient N α h)
    (fun r _ => by simpa only [pow_zero, mul_one] using firstSquarefreeCoefficient_norm_le N α hα h r)
  have hscalar : ‖((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)‖ =
      (h.divisors.card : ℝ) / Real.sqrt h := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ)),
      abs_of_nonneg (Real.sqrt_nonneg (h : ℝ))]
  rw [twistGoodHeadAverage_eq_periodic w A B d N α hh R
    (fun r hr => (hR r hr).2.2.2.1), norm_mul, hscalar]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (h.divisors.card : ℝ) / Real.sqrt h by positivity)
  exact hm.trans_eq (by dsimp only [PolynomialDyadic.sixTerms]; ring)

theorem twistGoodHeadAverage_fallback_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B L : ℝ, 1 ≤ A → 1 ≤ B → 0 < L →
      ∀ d h : ℕ, Squarefree d → d.Coprime 6 → d.Coprime h → 0 < h →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ d.Coprime r) →
        (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := twistGoodHeadPeriod d h
      ‖twistGoodHeadAverage w A B d N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨U, C, hC, hblock⟩ := twistGoodHeadAverage_fallback_bound poisson hMS hH hε
  obtain ⟨B₀, hB₀, hsum⟩ := PolynomialDyadic.weighted_sixTerms_sum_bound
  refine ⟨U, C * B₀, mul_pos hC hB₀, ?_⟩
  intro w A B L hA hB hL d h hd hd6 hdh hh N α hα R hR hRL
  dsimp only
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let c := twistGoodHeadPeriod d h
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr
    (twistGoodHeadPeriod_pos (Nat.pos_of_ne_zero hd.ne_zero) h)
  let K := C * ((h.divisors.card : ℝ) / Real.sqrt h) *
    (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hscale (j : ℕ) (hj : j ∈ PolynomialDyadic.scales R) : (2 : ℝ) ^ j ≤ L :=
    PolynomialDyadic.scale_le_of_mem R (fun r hr => (hR r hr).1) hRL hj
  have hpoint (j : ℕ) :
      ‖twistGoodHeadAverage w A B d N α h (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
    hblock w A B ((2 : ℝ) ^ j) hA hB (by positivity) d h hd hd6 hdh hh N α hα
      (PolynomialDyadic.support R j) (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [twistGoodHeadAverage_eq_dyadic hH w A B hA0 hB0 d N α h R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖twistGoodHeadAverage w A B d N α h (PolynomialDyadic.support R j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R, K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
        PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε * PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (B₀ * ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L) :=
      mul_le_mul_of_nonneg_left
        (hsum ε hε.le c A B L hc hA0 hB0 hL (PolynomialDyadic.scales R) hscale) hK
    _ = _ := by dsimp only [K, c]; ring

theorem twistGoodHeadAverage_fallback_full_tail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ h N : ℕ, 0 < h → 0 < N → ∀ α : ℕ → ℂ,
        (∀ n, ‖α n‖ ≤ 1) → (∀ n, ¬ d.Coprime n → α n = 0) →
      let c := twistGoodHeadPeriod d h
      let L := (N : ℝ) / (h : ℝ)
      ‖twistGoodHeadAverage w A B d N α h (polynomialNontrivialTails N h)‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨U, C, hC, hbound⟩ := twistGoodHeadAverage_fallback_all_lengths_bound poisson hMS hH hε
  refine ⟨U, C, hC, ?_⟩
  intro w A B hA hB d hd hd6 h N hh hN α hα hz
  dsimp only
  by_cases hdh : d.Coprime h
  · rw [twistGoodHeadAverage_eq_coprime_filter w A B d N α hz]
    apply hbound w A B ((N : ℝ) / (h : ℝ)) hA hB (by positivity)
      d h hd hd6 hdh hh N α hα
    · intro r hr
      obtain ⟨hr, hdr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hsf, hr6, hhr⟩ := polynomialNontrivialTails_conditions N h hr
      exact ⟨hr1, hsf, hr6, hhr, hdr⟩
    · intro r hr
      exact polynomialNontrivialTails_length N hh (Finset.mem_filter.mp hr).1
  · rw [twistGoodHeadAverage_eq_zero_of_not_coprime w A B d N α hz hdh, norm_zero]
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hB0 : 0 < B := zero_lt_one.trans_le hB
    have hW := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    exact mul_nonneg (by positivity) (PolynomialDyadic.sixTerms_nonneg
      (Nat.cast_nonneg _) hA0.le hB0.le (by positivity))

#print axioms twistGoodHeadAverage_fallback_bound
#print axioms twistGoodHeadAverage_fallback_all_lengths_bound
#print axioms twistGoodHeadAverage_fallback_full_tail_bound

end EllipticFirstMoment
