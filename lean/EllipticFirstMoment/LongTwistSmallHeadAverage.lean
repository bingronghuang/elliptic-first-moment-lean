import EllipticFirstMoment.LongTwistSupport
import EllipticFirstMoment.LongTwistPeriodLoss

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# Small heads in the actual prime-twisted polynomial

The Jacobi phases and the good-reduction indicator occur on the left.
The original head and tail sets are unchanged; their noncoprime terms
vanish by the proved identities. The enlarged-period cost is extracted
only after applying the actual periodic estimate.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem twistGoodHeadAverage_long_small_heads_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J S : ℝ, 1 ≤ Y → 1 ≤ J → J ≤ Y → 0 < S →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ N : ℕ, 0 < N → ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      ‖∑ h ∈ H, twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
          d N (twistCoefficientPhase d β) h (polynomialNontrivialTails N h)‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (d : ℝ) ^ (7 + η) * (Y * (N : ℝ)) ^ η * S ^ δ * LongHead.terms Y N J S := by
  obtain ⟨U, C₀, hC₀, hblock⟩ :=
    twistGoodHeadAverage_long_full_tail_bound poisson hMS hLS hOLS hH hη
  obtain ⟨C₁, hC₁, hsum⟩ := LongHead.expanded_period_head_sum_bound 1 hη.le hδ
  refine ⟨U, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w Y J S hY hJ hJY hS d hd hd6 N hN β hβ H hHeads
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd0
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  let W := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N
          (twistCoefficientPhase d β) h (polynomialNontrivialTails N h)‖ ≤
        (C₀ * W) * (((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
          ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ) * Y * ((N : ℝ) / (h : ℝ))) ^ η *
          rawLongPeriodicError ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ)) Y
            ((N : ℝ) / (h : ℝ)) J) := by
    have hb := hblock w Y J hY hJ hJY d hd hd6 h N (hHeads h hh).1 hN
      (twistCoefficientPhase d β) (twistCoefficientPhase_norm_le d β hβ)
      (fun n hn => twistCoefficientPhase_eq_zero hd0 β hn)
    dsimp only at hb
    simp only [twistGoodHeadPeriod, Nat.cast_mul] at hb
    convert hb using 1 <;> dsimp only [W] <;> ring
  calc
    _ ≤ ∑ h ∈ H, ‖twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        d N (twistCoefficientPhase d β) h (polynomialNontrivialTails N h)‖ := norm_sum_le _ _
    _ ≤ (C₀ * W) * ∑ h ∈ H, ((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
        ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ) * Y * ((N : ℝ) / (h : ℝ))) ^ η *
        rawLongPeriodicError ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ)) Y
          ((N : ℝ) / (h : ℝ)) J := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    _ ≤ (C₀ * W) * (C₁ * (d : ℝ) ^ (7 + η) * (Y * (N : ℝ)) ^ η *
        S ^ δ * LongHead.terms Y N J S) :=
      mul_le_mul_of_nonneg_left
        (hsum d Y N J S hd1 hY0.le (Nat.cast_nonneg N) hJ0.le hS H hHeads)
        (mul_nonneg hC₀.le hW)
    _ = _ := by dsimp only [W]; ring

#print axioms twistGoodHeadAverage_long_small_heads_bound

end EllipticFirstMoment
