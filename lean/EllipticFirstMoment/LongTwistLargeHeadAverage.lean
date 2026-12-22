import EllipticFirstMoment.LongTwistFallbackBlock
import EllipticFirstMoment.LongFallbackHeadSum

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# Large heads in the actual twisted polynomial

The fallback has period powers at most three. Its enlarged period and
auxiliary power cost d^(3+epsilon). The existing proved Rankin tails
then sum the original heads with their Jacobi phase and good mask.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace LongFallbackHead

theorem sixTerms_mul_period_le {d c A B P : ℝ}
    (hd : 1 ≤ d) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    PolynomialDyadic.sixTerms (d * c) A B P ≤ d ^ 3 * PolynomialDyadic.sixTerms c A B P := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hd32 : d ^ (3 / 2 : ℝ) ≤ d ^ 3 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (3 / 2 : ℝ) ≤ 3)
  have hds : Real.sqrt d ≤ d ^ 3 := by
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] using
      Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 2 : ℝ) ≤ 3)
  have hd1 : d ≤ d ^ 3 := by
    simpa only [Real.rpow_one, Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 : ℝ) ≤ 3)
  let a := c ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2)
  let b := Real.sqrt c * Real.sqrt P / A
  let e := c * Real.sqrt P / B
  let f := c ^ 3 * P ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  calc
    _ = d ^ (3 / 2 : ℝ) * a + Real.sqrt d * b + d * e + d ^ 3 * f := by
      dsimp only [a, b, e, f, PolynomialDyadic.sixTerms]
      rw [Real.mul_rpow hd0.le hc, Real.sqrt_mul hd0.le, mul_pow]
      ring
    _ ≤ d ^ 3 * a + d ^ 3 * b + d ^ 3 * e + d ^ 3 * f :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hd32 ha) (mul_le_mul_of_nonneg_right hds hb))
        (mul_le_mul_of_nonneg_right hd1 he)) le_rfl
    _ = _ := by dsimp only [a, b, e, f, PolynomialDyadic.sixTerms]; ring

theorem weighted_sixTerms_mul_period_le {d c A B P ε : ℝ}
    (hd : 1 ≤ d) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    (d * c * P * A * B) ^ ε * PolynomialDyadic.sixTerms (d * c) A B P ≤
      d ^ (3 + ε) * ((c * P * A * B) ^ ε * PolynomialDyadic.sixTerms c A B P) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hpow : d ^ ε * (d ^ 3 : ℝ) = d ^ (3 + ε) := by
    rw [← Real.rpow_ofNat d 3, ← Real.rpow_add hd0]
    congr 1
    ring
  calc
    _ ≤ (d * c * P * A * B) ^ ε * (d ^ 3 * PolynomialDyadic.sixTerms c A B P) :=
      mul_le_mul_of_nonneg_left (sixTerms_mul_period_le hd hc hA hB hP) (by positivity)
    _ = (d ^ ε * d ^ 3) * ((c * P * A * B) ^ ε * PolynomialDyadic.sixTerms c A B P) := by
      rw [show d * c * P * A * B = d * (c * P * A * B) by ring,
        Real.mul_rpow hd0.le (by positivity)]
      ring
    _ = _ := by rw [hpow]

end LongFallbackHead

theorem twistGoodHeadAverage_large_heads_fallback_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ N : ℕ, 0 < N → ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ∀ S : ℝ, 0 < S → ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N) →
      ‖∑ h ∈ H, twistGoodHeadAverage w A B d N (twistCoefficientPhase d β) h
          (polynomialNontrivialTails N h)‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (d : ℝ) ^ (3 + ε) *
          ((N : ℝ) * A * B) ^ ε * (N : ℝ) ^ η * LongFallbackHead.fallbackTerms A B N S δ := by
  obtain ⟨U, C₀, hC₀, hblock⟩ := twistGoodHeadAverage_fallback_full_tail_bound poisson hMS hH hε
  obtain ⟨C₁, hC₁, hsum⟩ :=
    LongFallbackHead.weighted_sixTerms_large_head_sum_bound 1 hε.le hη hδ hδmax
  refine ⟨U, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w A B hA hB d hd hd6 N hN β hβ S hS H hheads
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd0
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let W := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ‖twistGoodHeadAverage w A B d N (twistCoefficientPhase d β) h
          (polynomialNontrivialTails N h)‖ ≤
        (C₀ * W * (d : ℝ) ^ (3 + ε)) *
          (((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
            ((formalCoefficientPeriodNat h : ℝ) * ((N : ℝ) / (h : ℝ)) * A * B) ^ ε *
              PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B ((N : ℝ) / (h : ℝ))) := by
    have hb := hblock w A B hA hB d hd hd6 h N (hheads h hh).1 hN
      (twistCoefficientPhase d β) (twistCoefficientPhase_norm_le d β hβ)
      (fun n hn => twistCoefficientPhase_eq_zero hd0 β hn)
    dsimp only at hb
    simp only [twistGoodHeadPeriod, Nat.cast_mul] at hb
    have hp := LongFallbackHead.weighted_sixTerms_mul_period_le (ε := ε)
      hd1 (Nat.cast_nonneg (formalCoefficientPeriodNat h)) hA0.le hB0.le
      (show 0 ≤ (N : ℝ) / (h : ℝ) by positivity)
    have hm := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ C₀ * ((h.divisors.card : ℝ) / Real.sqrt h) * W by positivity)
    calc
      _ ≤ C₀ * ((h.divisors.card : ℝ) / Real.sqrt h) * W *
          ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ) * ((N : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms ((d : ℝ) * (formalCoefficientPeriodNat h : ℝ)) A B
            ((N : ℝ) / (h : ℝ)) := hb
      _ ≤ _ := by convert hm using 1 <;> ring
  calc
    _ ≤ ∑ h ∈ H, ‖twistGoodHeadAverage w A B d N (twistCoefficientPhase d β) h
        (polynomialNontrivialTails N h)‖ := norm_sum_le _ _
    _ ≤ (C₀ * W * (d : ℝ) ^ (3 + ε)) * ∑ h ∈ H,
        ((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
          ((formalCoefficientPeriodNat h : ℝ) * ((N : ℝ) / (h : ℝ)) * A * B) ^ ε *
            PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B ((N : ℝ) / (h : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    _ ≤ (C₀ * W * (d : ℝ) ^ (3 + ε)) * (C₁ * ((N : ℝ) * A * B) ^ ε *
        (N : ℝ) ^ η * LongFallbackHead.fallbackTerms A B N S δ) :=
      mul_le_mul_of_nonneg_left (hsum A B N S hA0 hB0 hN1 hS H hheads) (by positivity)
    _ = _ := by dsimp only [W]; ring

#print axioms LongFallbackHead.sixTerms_mul_period_le
#print axioms LongFallbackHead.weighted_sixTerms_mul_period_le
#print axioms twistGoodHeadAverage_large_heads_fallback_bound

end EllipticFirstMoment
