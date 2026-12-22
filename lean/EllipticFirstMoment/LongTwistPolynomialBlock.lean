import EllipticFirstMoment.LongTwistPeriodicData
import EllipticFirstMoment.LongDyadicSummation

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual good-reduction-filtered long polynomial blocks

The enlarged period is d*c(h). Squarefreeness, the fixed small-prime
part and coprimality with the original squarefree tails are proved from
the actual head and twist. The norm bound is an application of the
proved raw periodic theorem to the literal good-reduction residue mask.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem twistGoodHeadPeriod_shape {d h : ℕ}
    (hd : Squarefree d) (hd6 : d.Coprime 6) (hdh : d.Coprime h) :
    ∃ c₁ : ℕ, twistGoodHeadPeriod d h = (2 ^ 7 * 3 ^ 7) * c₁ ∧
      0 < c₁ ∧ (2 ^ 7 * 3 ^ 7 : ℕ).Coprime c₁ ∧ Squarefree c₁ := by
  let t := ∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p
  have ht : Squarefree t := formalCoefficientPeriod_high_product_squarefree h
  have ht6 : t.Coprime 6 := formalCoefficientPeriod_high_product_coprime_six h
  have hc : (formalCoefficientPeriodNat h).Coprime d :=
    formalCoefficientPeriodNat_coprime hdh.symm hd6
  have htdiv : t ∣ formalCoefficientPeriodNat h := Nat.dvd_mul_left t _
  have hbdiv : (2 ^ 7 * 3 ^ 7 : ℕ) ∣ formalCoefficientPeriodNat h := Nat.dvd_mul_right _ t
  have hdt : d.Coprime t := hc.symm.of_dvd_right htdiv
  have hbd : (2 ^ 7 * 3 ^ 7 : ℕ).Coprime d := hc.of_dvd_left hbdiv
  have hbt : (2 ^ 7 * 3 ^ 7 : ℕ).Coprime t :=
    ((ht6.of_dvd_right (by decide : 2 ∣ 6)).symm.pow_left 7).mul_left
      ((ht6.of_dvd_right (by decide : 3 ∣ 6)).symm.pow_left 7)
  refine ⟨d * t, ?_, mul_pos (Nat.pos_of_ne_zero hd.ne_zero)
    (Nat.pos_of_ne_zero ht.ne_zero), hbd.mul_right hbt, (Nat.squarefree_mul hdt).mpr ⟨hd, ht⟩⟩
  dsimp [twistGoodHeadPeriod, formalCoefficientPeriodNat, t]
  ring

theorem twistGoodHeadBlock_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (d N : ℕ) (α : ℕ → ℂ) (h : ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ => w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
      (if ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2) then
        formalHeadPolynomialBlock n.1 n.2 N α h R else 0)) := by
  have hs := formalHeadPolynomialBlock_lattice_summable hH w A B hA hB N α h R
  refine (hs.indicator
    {n : ℤ × ℤ | ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2)}).congr ?_
  intro n
  simp only [Set.indicator_apply, Set.mem_setOf_eq, mul_ite, mul_zero]

theorem twistGoodHeadAverage_eq_dyadic
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (d N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (R : Finset ℕ) :
    twistGoodHeadAverage w A B d N α h R =
      ∑ j ∈ PolynomialDyadic.scales R,
        twistGoodHeadAverage w A B d N α h (PolynomialDyadic.support R j) := by
  have he (n : ℤ × ℤ) : formalHeadPolynomialBlock n.1 n.2 N α h R =
      ∑ j ∈ PolynomialDyadic.scales R,
        formalHeadPolynomialBlock n.1 n.2 N α h (PolynomialDyadic.support R j) :=
    PolynomialDyadic.sum_eq_sum_scales R _
  have hw (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        (if ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2) then
          formalHeadPolynomialBlock n.1 n.2 N α h R else 0) =
      ∑ j ∈ PolynomialDyadic.scales R, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        (if ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2) then
          formalHeadPolynomialBlock n.1 n.2 N α h (PolynomialDyadic.support R j) else 0) := by
    by_cases hg : ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2)
    · simp only [if_pos hg]
      rw [he, Finset.mul_sum]
    · simp only [if_neg hg, mul_zero, Finset.sum_const_zero]
  unfold twistGoodHeadAverage
  simp_rw [hw]
  rw [Summable.tsum_finsetSum (fun j _ => twistGoodHeadBlock_lattice_summable
    hH w A B hA hB d N α h (PolynomialDyadic.support R j)), Finset.sum_div] <;> rfl

theorem twistGoodHeadAverage_long_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y P J : ℝ, 1 ≤ Y → 0 < P → 1 ≤ J → J ≤ Y →
      ∀ d h : ℕ, Squarefree d → d.Coprime 6 → d.Coprime h → 0 < h →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ d.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := twistGoodHeadPeriod d h
      ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * P) ^ η * rawLongPeriodicError c Y P J := by
  obtain ⟨U, C, hC, hbound⟩ := raw_formal_long_periodic_bound poisson hMS hLS hOLS 0 hη
  refine ⟨U, C, hC, ?_⟩
  intro w Y P J hY hP hJ hJY d h hd hd6 hdh hh N α hα R hR hRP
  dsimp only
  letI : NeZero d := ⟨hd.ne_zero⟩
  obtain ⟨c₁, hc, hc₁, hcop, hsf⟩ := twistGoodHeadPeriod_shape hd hd6 hdh
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧
      (twistGoodHeadPeriod d h).Coprime r := by
    intro r hr
    refine ⟨(hR r hr).1, (hR r hr).2.1, (hR r hr).2.2.1, ?_⟩
    exact (hR r hr).2.2.2.2.mul_left
      (formalCoefficientPeriodNat_coprime (hR r hr).2.2.2.1 (hR r hr).2.2.1)
  have hb := hbound w Y P J hY hP hJ hJY (twistGoodHeadPeriod d h) c₁
    hc hc₁ hcop hsf (twistGoodHeadResidueWeight d h)
    (twistGoodHeadResidueWeight_norm_le_one hH d hh) R hRfull hRP 1 (by norm_num)
    (firstSquarefreeCoefficient N α h)
    (fun r _ => by simpa only [pow_zero, mul_one] using firstSquarefreeCoefficient_norm_le N α hα h r)
  have hscalar : ‖((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)‖ =
      (h.divisors.card : ℝ) / Real.sqrt h := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ)),
      abs_of_nonneg (Real.sqrt_nonneg (h : ℝ))]
  rw [twistGoodHeadAverage_eq_periodic w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α hh R
    (fun r hr => (hR r hr).2.2.2.1), norm_mul, hscalar]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (h.divisors.card : ℝ) / Real.sqrt h by positivity)
  exact hm.trans_eq (by ring)

theorem twistGoodHeadAverage_long_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y L J : ℝ, 1 ≤ Y → 0 < L → 1 ≤ J → J ≤ Y →
      ∀ d h : ℕ, Squarefree d → d.Coprime 6 → d.Coprime h → 0 < h →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ d.Coprime r) →
        (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := twistGoodHeadPeriod d h
      ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J := by
  obtain ⟨U, C, hC, hblock⟩ := twistGoodHeadAverage_long_bound poisson hMS hLS hOLS hH hη
  obtain ⟨B, hB, hsum⟩ := rawLongPeriodicError_dyadic_sum_bound
  refine ⟨U, C * B, mul_pos hC hB, ?_⟩
  intro w Y L J hY hL hJ hJY d h hd hd6 hdh hh N α hα R hR hRL
  dsimp only
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hA : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB' : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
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
      ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α h (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J :=
    hblock w Y ((2 : ℝ) ^ j) J hY (by positivity) hJ hJY d h hd hd6 hdh hh N α hα
      (PolynomialDyadic.support R j) (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [twistGoodHeadAverage_eq_dyadic hH w _ _ hA hB' d N α h R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α h (PolynomialDyadic.support R j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        K * ((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * Y * (2 : ℝ) ^ j) ^ η * rawLongPeriodicError c Y ((2 : ℝ) ^ j) J) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (B * ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J) :=
      mul_le_mul_of_nonneg_left
        (hsum η hη.le c Y L J hc hY0 hL (zero_lt_one.trans_le hJ) (PolynomialDyadic.scales R) hscale) hK
    _ = _ := by dsimp only [K, c]; ring

#print axioms twistGoodHeadPeriod_shape
#print axioms twistGoodHeadBlock_lattice_summable
#print axioms twistGoodHeadAverage_eq_dyadic
#print axioms twistGoodHeadAverage_long_bound
#print axioms twistGoodHeadAverage_long_all_lengths_bound

end EllipticFirstMoment
