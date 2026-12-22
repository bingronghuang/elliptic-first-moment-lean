import EllipticFirstMoment.LongHeadSeries
import EllipticFirstMoment.PolynomialFullHeadSummation

set_option autoImplicit false

/-!
# The large-head fallback in the long polynomial mean

The first two normalized head weights use the Rankin tails starting at
S. The remaining two use the actual head sums up to N. The actual period
epsilon is extracted before summing the heads, using c(h) N/h <= c0 N.
The endpoint concerns the original finite head averages and retains the
three named classical inputs used in the six-term block estimate.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace LongFallbackHead

open PolynomialFullHead

noncomputable def fallbackTerms (A B N S δ : ℝ) : ℝ :=
  (N * (1 / (Real.sqrt A * B) + 1 / A ^ 2) + Real.sqrt N / A) * S ^ (-δ) +
    Real.sqrt N / B +
    N ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))

theorem fallbackTerms_nonneg {A B N S δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) (hS : 0 ≤ S) :
    0 ≤ fallbackTerms A B N S δ := by
  unfold fallbackTerms
  positivity

/-- Sum the six terms over any finite collection of actual heads with
S <= h <= N. The divisor power is independent of the two Rankin powers. -/
theorem sixTerms_large_head_sum_bound (k : ℕ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B N S : ℝ, 0 < A → 0 < B → 1 ≤ N → 0 < S →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (N / (h : ℝ))) ≤
          C * N ^ η * fallbackTerms A B N S δ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := head_fallback_rad_three_halves_tail k hδ hδmax
  obtain ⟨C₂, hC₂, hb₂⟩ := head_fallback_rad_half_tail k hδ hδmax
  obtain ⟨C₃, hC₃, hb₃⟩ := head_raw_rad_one_head k hη
  obtain ⟨C₄, hC₄, hb₄⟩ := head_raw_rad_three_head k hη
  let C : ℝ := periodConstant ^ (3 / 2 : ℝ) * C₁ +
    Real.sqrt periodConstant * C₂ + periodConstant * C₃ + periodConstant ^ 3 * C₄
  have hC : 0 < C := by dsimp [C]; have := periodConstant_pos; positivity
  refine ⟨C, hC, ?_⟩
  intro A B N S hA hB hN hS H hH
  have hcpos : 0 < periodConstant := periodConstant_pos
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hpow : 1 ≤ N ^ η := Real.one_le_rpow hN hη.le
  have hCp : C ≤ C * N ^ η := by nlinarith
  have hSp : 0 ≤ S ^ (-δ) := Real.rpow_nonneg hS.le _
  have hp₁ : 0 ≤ periodConstant ^ (3 / 2 : ℝ) * C₁ := by positivity
  have hp₂ : 0 ≤ Real.sqrt periodConstant * C₂ := by positivity
  have hp₃ : 0 ≤ periodConstant * C₃ := by positivity
  have hp₄ : 0 ≤ periodConstant ^ 3 * C₄ := by positivity
  have hC₁' : periodConstant ^ (3 / 2 : ℝ) * C₁ ≤ C := by
    dsimp only [C]; linarith
  have hC₂' : Real.sqrt periodConstant * C₂ ≤ C := by
    dsimp only [C]; linarith
  have hC₃' : periodConstant * C₃ ≤ C := by
    dsimp only [C]; linarith
  have hC₄' : periodConstant ^ 3 * C₄ ≤ C := by
    dsimp only [C]; linarith
  have htail (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) :=
    ⟨(hH h hh).1, (hH h hh).2.1, (hH h hh).2.2.1⟩
  have hhead (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N :=
    ⟨(hH h hh).1, (hH h hh).2.1, (hH h hh).2.2.2⟩
  have hb₁' : periodConstant ^ (3 / 2 : ℝ) *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h) ≤
        C * N ^ η * S ^ (-δ) := by
    calc
      _ ≤ periodConstant ^ (3 / 2 : ℝ) * (C₁ * S ^ (-δ)) :=
        mul_le_mul_of_nonneg_left (hb₁ S hS H htail) (by positivity)
      _ = (periodConstant ^ (3 / 2 : ℝ) * C₁) * S ^ (-δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC₁'.trans hCp) hSp
  have hb₂' : Real.sqrt periodConstant *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h) ≤
        C * N ^ η * S ^ (-δ) := by
    calc
      _ ≤ Real.sqrt periodConstant * (C₂ * S ^ (-δ)) :=
        mul_le_mul_of_nonneg_left (hb₂ S hS H htail) (Real.sqrt_nonneg _)
      _ = (Real.sqrt periodConstant * C₂) * S ^ (-δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC₂'.trans hCp) hSp
  have hb₃' : periodConstant *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h) ≤ C * N ^ η := by
    calc
      _ ≤ periodConstant * (C₃ * N ^ η) :=
        mul_le_mul_of_nonneg_left (hb₃ N hNpos H hhead) periodConstant_pos.le
      _ = (periodConstant * C₃) * N ^ η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₃' (by positivity)
  have hb₄' : periodConstant ^ 3 *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h) ≤ C * N ^ η := by
    calc
      _ ≤ periodConstant ^ 3 * (C₄ * N ^ η) :=
        mul_le_mul_of_nonneg_left (hb₄ N hNpos H hhead) (by positivity)
      _ = (periodConstant ^ 3 * C₄) * N ^ η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₄' (by positivity)
  let a : ℝ := N * (1 / (Real.sqrt A * B) + 1 / A ^ 2)
  let b : ℝ := Real.sqrt N / A
  let d : ℝ := Real.sqrt N / B
  let e : ℝ := N ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (N / (h : ℝ)) ≤
        a * (periodConstant ^ (3 / 2 : ℝ) *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h)) +
        b * (Real.sqrt periodConstant *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h)) +
        d * (periodConstant * ((h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h)) +
        e * (periodConstant ^ 3 * ((h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h)) := by
    have hp := sixTerms_mono_period (Nat.cast_nonneg (formalCoefficientPeriodNat h))
      (period_le_radical h) hA.le hB.le (div_nonneg hNpos.le (Nat.cast_nonneg h))
    calc
      _ ≤ (h.divisors.card : ℝ) ^ k *
          (PolynomialDyadic.sixTerms (periodConstant * radical h) A B (N / (h : ℝ)) /
            Real.sqrt h) := by
        have hm := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg h))
          (pow_nonneg (Nat.cast_nonneg h.divisors.card) k)
        convert hm using 1 <;> ring
      _ = _ := by
        rw [period_majorant_normalize hNpos.le (hH h hh).1 A B]
        dsimp only [a, b, d, e]
        ring
  calc
    _ ≤ ∑ h ∈ H,
        (a * (periodConstant ^ (3 / 2 : ℝ) *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h)) +
        b * (Real.sqrt periodConstant *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h)) +
        d * (periodConstant * ((h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h)) +
        e * (periodConstant ^ 3 * ((h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h))) :=
      Finset.sum_le_sum hpoint
    _ = a * (periodConstant ^ (3 / 2 : ℝ) *
        (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h)) +
      b * (Real.sqrt periodConstant *
        (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h)) +
      d * (periodConstant * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h)) +
      e * (periodConstant ^ 3 * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * (C * N ^ η * S ^ (-δ)) + b * (C * N ^ η * S ^ (-δ)) +
        d * (C * N ^ η) + e * (C * N ^ η) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hb₁' ha) (mul_le_mul_of_nonneg_left hb₂' hb))
        (mul_le_mul_of_nonneg_left hb₃' hd)) (mul_le_mul_of_nonneg_left hb₄' he)
    _ = _ := by dsimp only [a, b, d, e, fallbackTerms]; ring

/-- Extract the true period epsilon before applying the fallback head sum. -/
theorem weighted_sixTerms_large_head_sum_bound (k : ℕ) {ε η δ : ℝ}
    (hε : 0 ≤ ε) (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B N S : ℝ, 0 < A → 0 < B → 1 ≤ N → 0 < S →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        ((formalCoefficientPeriodNat h : ℝ) * (N / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (N / (h : ℝ))) ≤
        C * (N * A * B) ^ ε * N ^ η * fallbackTerms A B N S δ := by
  obtain ⟨C, hC, hsum⟩ := sixTerms_large_head_sum_bound k hη hδ hδmax
  refine ⟨C * periodConstant ^ ε, mul_pos hC (Real.rpow_pos_of_pos periodConstant_pos _), ?_⟩
  intro A B N S hA hB hN hS H hH
  have hcpos : 0 < periodConstant := periodConstant_pos
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((formalCoefficientPeriodNat h : ℝ) * (N / (h : ℝ)) * A * B) ^ ε ≤
        (periodConstant * N * A * B) ^ ε := by
    apply Real.rpow_le_rpow (by positivity) _ hε
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (period_length_le (hH h hh).1 hNpos.le) hA.le) hB.le
  calc
    _ ≤ ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (periodConstant * N * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (N / (h : ℝ)) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoint h hh) (by positivity))
        (PolynomialDyadic.sixTerms_nonneg (Nat.cast_nonneg _) hA.le hB.le
          (div_nonneg hNpos.le (Nat.cast_nonneg h))))
    _ = (periodConstant * N * A * B) ^ ε *
        ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (N / (h : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ (periodConstant * N * A * B) ^ ε * (C * N ^ η * fallbackTerms A B N S δ) :=
      mul_le_mul_of_nonneg_left (hsum A B N S hA hB hN hS H hH) (by positivity)
    _ = _ := by
      rw [show periodConstant * N * A * B = periodConstant * (N * A * B) by ring,
        Real.mul_rpow periodConstant_pos.le (by positivity)]
      ring

end LongFallbackHead

/-- The actual polynomial tails over any finite large-head collection.
All epsilon losses and the positive constant are uniform in the cutoffs. -/
theorem formalPolynomialLargeHeadFallback_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ S : ℝ, 0 < S → ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N) →
      ‖∑ h ∈ H,
        formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h)‖ ≤
          C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
            ((N : ℝ) * A * B) ^ ε * (N : ℝ) ^ η *
              LongFallbackHead.fallbackTerms A B N S δ := by
  obtain ⟨U, C₀, hC₀, hblock⟩ := formalHeadPolynomialAverage_full_tail_bound poisson hMS hH hε
  obtain ⟨C₁, hC₁, hsum⟩ :=
    LongFallbackHead.weighted_sixTerms_large_head_sum_bound 1 hε.le hη hδ hδmax
  refine ⟨U, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w A B hA hB N hN α hα S hS H hheads
  let W : ℝ := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hN1 : 1 ≤ (N : ℝ) := by
    have hn : 1 ≤ N := hN
    exact_mod_cast hn
  calc
    _ ≤ ∑ h ∈ H,
        ‖formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h)‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, C₀ * ((h.divisors.card : ℝ) / Real.sqrt h) * W *
        ((formalCoefficientPeriodNat h : ℝ) * ((N : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B ((N : ℝ) / (h : ℝ)) :=
      Finset.sum_le_sum (fun h hh => hblock w A B hA hB h N (hheads h hh).1 hN α hα)
    _ = (C₀ * W) * ∑ h ∈ H, ((h.divisors.card : ℝ) ^ 1 / Real.sqrt h) *
        ((formalCoefficientPeriodNat h : ℝ) * ((N : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B ((N : ℝ) / (h : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [pow_one]
      ring
    _ ≤ (C₀ * W) * (C₁ * ((N : ℝ) * A * B) ^ ε * (N : ℝ) ^ η *
        LongFallbackHead.fallbackTerms A B N S δ) :=
      mul_le_mul_of_nonneg_left (hsum A B N S hApos hBpos hN1 hS H hheads)
        (mul_nonneg hC₀.le hW)
    _ = _ := by dsimp only [W]; ring

#print axioms LongFallbackHead.fallbackTerms
#print axioms LongFallbackHead.fallbackTerms_nonneg
#print axioms LongFallbackHead.sixTerms_large_head_sum_bound
#print axioms LongFallbackHead.weighted_sixTerms_large_head_sum_bound
#print axioms formalPolynomialLargeHeadFallback_bound

end EllipticFirstMoment
