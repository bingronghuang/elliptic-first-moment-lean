import EllipticFirstMoment.LongTwistPolynomialBlock

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual vanishing terms in the twisted polynomial

The Jacobi coefficient is zero when an index is not coprime to d.
This deletes the corresponding heads and tails by exact identities;
no change is made to the original polynomial cutoff. The final theorem
bounds every original head, including those that vanish identically.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def twistCoefficientPhase (d : ℕ) (β : ℕ → ℂ) (n : ℕ) : ℂ :=
  β n * (jacobiSym (n : ℤ) d : ℂ)

theorem twistCoefficientPhase_norm_le (d : ℕ) (β : ℕ → ℂ)
    (hβ : ∀ n, ‖β n‖ ≤ 1) (n : ℕ) : ‖twistCoefficientPhase d β n‖ ≤ 1 := by
  have hχ : ‖(jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> rw [h] <;> norm_num
  rw [twistCoefficientPhase, norm_mul]
  exact (mul_le_mul (hβ n) hχ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem twistCoefficientPhase_eq_zero {d : ℕ} (hd : 0 < d)
    (β : ℕ → ℂ) {n : ℕ} (hn : ¬ d.Coprime n) : twistCoefficientPhase d β n = 0 := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hcop : ¬ n.Coprime d := fun hc => hn hc.symm
  have hg : (n : ℤ).gcd (d : ℤ) ≠ 1 := by
    simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using hcop
  have hz := (jacobiSym.eq_zero_iff_not_coprime (a := (n : ℤ)) (b := d)).mpr hg
  simp only [twistCoefficientPhase, hz, Int.cast_zero, mul_zero]

theorem formalHeadPolynomialBlock_eq_coprime_filter
    (a b : ℤ) (d N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ¬ d.Coprime n → α n = 0) (h : ℕ) (R : Finset ℕ) :
    formalHeadPolynomialBlock a b N α h R =
      formalHeadPolynomialBlock a b N α h (R.filter (fun r => d.Coprime r)) := by
  unfold formalHeadPolynomialBlock
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hdr : d.Coprime r
  · simp only [if_pos hdr]
  · have hz : α (h * r) = 0 := hα _ (fun hc => hdr (hc.of_dvd_right (Nat.dvd_mul_left r h)))
    simp only [if_neg hdr, hz, zero_mul, zero_div, ite_self]

theorem formalHeadPolynomialBlock_eq_zero_of_not_coprime
    (a b : ℤ) (d N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ¬ d.Coprime n → α n = 0) {h : ℕ} (hdh : ¬ d.Coprime h)
    (R : Finset ℕ) : formalHeadPolynomialBlock a b N α h R = 0 := by
  unfold formalHeadPolynomialBlock
  apply Finset.sum_eq_zero
  intro r hr
  have hz : α (h * r) = 0 := hα _ (fun hc => hdh (hc.of_dvd_right (Nat.dvd_mul_right h r)))
  simp only [hz, zero_mul, zero_div, ite_self]

theorem twistGoodHeadAverage_eq_coprime_filter
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (d N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ¬ d.Coprime n → α n = 0) (h : ℕ) (R : Finset ℕ) :
    twistGoodHeadAverage w A B d N α h R =
      twistGoodHeadAverage w A B d N α h (R.filter (fun r => d.Coprime r)) := by
  unfold twistGoodHeadAverage
  congr 1
  apply tsum_congr
  intro n
  rw [formalHeadPolynomialBlock_eq_coprime_filter n.1 n.2 d N α hα h R]

theorem twistGoodHeadAverage_eq_zero_of_not_coprime
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (d N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ¬ d.Coprime n → α n = 0) {h : ℕ} (hdh : ¬ d.Coprime h)
    (R : Finset ℕ) : twistGoodHeadAverage w A B d N α h R = 0 := by
  unfold twistGoodHeadAverage
  simp only [formalHeadPolynomialBlock_eq_zero_of_not_coprime _ _ d N α hα hdh R,
    ite_self, mul_zero, tsum_zero, zero_div]

theorem twistGoodHeadAverage_long_full_tail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J : ℝ, 1 ≤ Y → 1 ≤ J → J ≤ Y →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ h N : ℕ, 0 < h → 0 < N → ∀ α : ℕ → ℂ,
        (∀ n, ‖α n‖ ≤ 1) → (∀ n, ¬ d.Coprime n → α n = 0) →
      let c := twistGoodHeadPeriod d h
      let L := (N : ℝ) / (h : ℝ)
      ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N α h
          (polynomialNontrivialTails N h)‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * L) ^ η * rawLongPeriodicError c Y L J := by
  obtain ⟨U, C, hC, hbound⟩ := twistGoodHeadAverage_long_all_lengths_bound
    poisson hMS hLS hOLS hH hη
  refine ⟨U, C, hC, ?_⟩
  intro w Y J hY hJ hJY d hd hd6 h N hh hN α hα hz
  dsimp only
  by_cases hdh : d.Coprime h
  · rw [twistGoodHeadAverage_eq_coprime_filter w _ _ d N α hz]
    apply hbound w Y ((N : ℝ) / (h : ℝ)) J hY (by positivity) hJ hJY
      d h hd hd6 hdh hh N α hα
    · intro r hr
      obtain ⟨hr, hdr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hsf, hr6, hhr⟩ := polynomialNontrivialTails_conditions N h hr
      exact ⟨hr1, hsf, hr6, hhr, hdr⟩
    · intro r hr
      exact polynomialNontrivialTails_length N hh (Finset.mem_filter.mp hr).1
  · rw [twistGoodHeadAverage_eq_zero_of_not_coprime w _ _ d N α hz hdh, norm_zero]
    have hY0 : 0 < Y := zero_lt_one.trans_le hY
    have hJ0 : 0 < J := zero_lt_one.trans_le hJ
    have hW := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    exact mul_nonneg (by positivity) (rawLongPeriodicError_nonneg
      (Nat.cast_nonneg _) hY0.le (by positivity) hJ0.le)

#print axioms twistCoefficientPhase
#print axioms twistCoefficientPhase_norm_le
#print axioms twistCoefficientPhase_eq_zero
#print axioms formalHeadPolynomialBlock_eq_coprime_filter
#print axioms formalHeadPolynomialBlock_eq_zero_of_not_coprime
#print axioms twistGoodHeadAverage_eq_coprime_filter
#print axioms twistGoodHeadAverage_eq_zero_of_not_coprime
#print axioms twistGoodHeadAverage_long_full_tail_bound

end EllipticFirstMoment
