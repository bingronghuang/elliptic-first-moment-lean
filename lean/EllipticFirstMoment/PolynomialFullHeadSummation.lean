import EllipticFirstMoment.PolynomialDyadicSummation
import EllipticFirstMoment.HeadPowerfulSeries

set_option autoImplicit false

/-!
# Summing the actual nontrivial polynomial tails over all heads

The actual period is at most c0 times the radical and hence at most c0 h.
Its epsilon power is removed before summing h, with L=K/h. The remaining
four weights are exactly those in HeadPowerfulSeries, including the
small primes and the divisor power three for all square allocations.

The endpoint estimates concern the actual finite sums of the previously
defined lattice averages. They retain both original cutoffs, conjugate
coefficients and the three named upstream classical inputs. The r=1
decomposition is handled separately. Development source, not compiled.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace PolynomialFullHead

noncomputable def periodConstant : ℝ := (2 : ℝ) ^ 7 * 3 ^ 7

noncomputable def radical (h : ℕ) : ℝ := ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ)

noncomputable def momentTerms (A B K : ℝ) : ℝ :=
  K * (1 / (Real.sqrt A * B) + 1 / A ^ 2) + Real.sqrt K / A + Real.sqrt K / B +
    K ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))

theorem periodConstant_pos : 0 < periodConstant := by unfold periodConstant; positivity

theorem radical_pos (h : ℕ) : 0 < radical h := by
  apply Nat.cast_pos.mpr
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem period_le_radical (h : ℕ) :
    (formalCoefficientPeriodNat h : ℝ) ≤ periodConstant * radical h := by
  have hd : (∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p) ∣
      ∏ p ∈ h.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)
  have hp : 0 < ∏ p ∈ h.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hb := Nat.le_of_dvd hp hd
  have hbR : ((∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p : ℕ) : ℝ) ≤ radical h :=
    by dsimp only [radical]; exact_mod_cast hb
  simpa only [formalCoefficientPeriodNat, periodConstant, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_left hbR periodConstant_pos.le

theorem radical_le {h : ℕ} (hh : 0 < h) : radical h ≤ h := by
  dsimp only [radical]
  exact_mod_cast Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)

theorem period_length_le {h : ℕ} (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) :
    (formalCoefficientPeriodNat h : ℝ) * (K / (h : ℝ)) ≤ periodConstant * K := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp := (period_le_radical h).trans
    (mul_le_mul_of_nonneg_left (radical_le hh) periodConstant_pos.le)
  calc
    _ ≤ (periodConstant * (h : ℝ)) * (K / (h : ℝ)) :=
      mul_le_mul_of_nonneg_right hp (div_nonneg hK hhR.le)
    _ = _ := by field_simp [hhR.ne'] <;> ring

theorem momentTerms_nonneg {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ momentTerms A B K := by unfold momentTerms; positivity

theorem sixTerms_mono_period {c d A B P : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    PolynomialDyadic.sixTerms c A B P ≤ PolynomialDyadic.sixTerms d A B P := by
  have h₁ := Real.rpow_le_rpow hc hcd (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have h₂ := Real.sqrt_le_sqrt hcd
  have h₃ := pow_le_pow_left₀ hc hcd 3
  unfold PolynomialDyadic.sixTerms
  apply add_le_add
  · apply add_le_add
    · exact add_le_add
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg P)) hA)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg P)) hB
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hP _)) (by positivity)

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem length_factor {H : ℝ} (hH : 0 < H) (K : ℝ) :
    (K / H) / Real.sqrt H = K * H ^ (-(3 / 2 : ℝ)) := by
  rw [Real.rpow_neg hH.le, rpow_three_halves hH]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sqrt_length_factor {H K : ℝ} (hH : 0 < H) (hK : 0 ≤ K) :
    Real.sqrt (K / H) / Real.sqrt H = Real.sqrt K * H ^ (-1 : ℝ) := by
  rw [Real.sqrt_div hK, div_div, ← pow_two, Real.sq_sqrt hH.le,
    Real.rpow_neg_one, div_eq_mul_inv]

theorem three_halves_length_factor {H K : ℝ} (hH : 0 < H) (hK : 0 ≤ K) :
    (K / H) ^ (3 / 2 : ℝ) / Real.sqrt H = K ^ (3 / 2 : ℝ) * H ^ (-2 : ℝ) := by
  have hd : (H * Real.sqrt H) * Real.sqrt H = H ^ 2 := by
    calc
      _ = H * (Real.sqrt H) ^ 2 := by ring
      _ = H * H := by rw [Real.sq_sqrt hH.le]
      _ = _ := by ring
  rw [Real.div_rpow hK hH.le, Real.rpow_neg hH.le, Real.rpow_two,
    rpow_three_halves hH, div_div, hd, div_eq_mul_inv]

theorem period_majorant_normalize {K : ℝ} (hK : 0 ≤ K) {h : ℕ} (hh : 0 < h)
    (A B : ℝ) :
    PolynomialDyadic.sixTerms (periodConstant * radical h) A B (K / (h : ℝ)) /
        Real.sqrt h =
      periodConstant ^ (3 / 2 : ℝ) *
          (K * (1 / (Real.sqrt A * B) + 1 / A ^ 2)) * powerfulWeight (3 / 2) (3 / 2) h +
        Real.sqrt periodConstant * (Real.sqrt K / A) * powerfulWeight (1 / 2) 1 h +
        periodConstant * (Real.sqrt K / B) * powerfulWeight 1 1 h +
        periodConstant ^ 3 *
          (K ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) *
            powerfulWeight 3 2 h := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  unfold PolynomialDyadic.sixTerms
  rw [Real.mul_rpow periodConstant_pos.le (radical_pos h).le,
    Real.sqrt_mul periodConstant_pos.le, mul_pow]
  calc
    _ = periodConstant ^ (3 / 2 : ℝ) * radical h ^ (3 / 2 : ℝ) *
          ((K / (h : ℝ)) / Real.sqrt h) * (1 / (Real.sqrt A * B) + 1 / A ^ 2) +
        Real.sqrt periodConstant * Real.sqrt (radical h) *
          (Real.sqrt (K / (h : ℝ)) / Real.sqrt h) / A +
        periodConstant * radical h * (Real.sqrt (K / (h : ℝ)) / Real.sqrt h) / B +
        periodConstant ^ 3 * radical h ^ 3 *
          ((K / (h : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt h) *
            (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B)) := by ring
    _ = _ := by
      rw [length_factor hhR, sqrt_length_factor hhR hK,
        three_halves_length_factor hhR hK]
      dsimp only [powerfulWeight, radical]
      simp only [Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_one, Real.sqrt_eq_rpow]
      ring

/-- The four actual-head series sum the exact six terms after L=K/h.
The divisor exponent is fixed before every varying datum. -/
theorem sixTerms_head_sum_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B K : ℝ, 0 < A → 0 < B → 1 ≤ K →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ K) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (K / (h : ℝ))) ≤
          C * K ^ δ * momentTerms A B K := by
  obtain ⟨C₁, hC₁, hb₁⟩ := head_raw_rad_three_halves_sum k
  obtain ⟨C₂, hC₂, hb₂⟩ := head_raw_rad_half_sum k
  obtain ⟨C₃, hC₃, hb₃⟩ := head_raw_rad_one_head k hδ
  obtain ⟨C₄, hC₄, hb₄⟩ := head_raw_rad_three_head k hδ
  let C : ℝ := periodConstant ^ (3 / 2 : ℝ) * C₁ +
    Real.sqrt periodConstant * C₂ + periodConstant * C₃ + periodConstant ^ 3 * C₄
  have hC : 0 < C := by dsimp [C]; have := periodConstant_pos; positivity
  refine ⟨C, hC, ?_⟩
  intro A B K hA hB hK H hH
  have hcpos : 0 < periodConstant := periodConstant_pos
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hpow : 1 ≤ K ^ δ := Real.one_le_rpow hK hδ.le
  have hCp : C ≤ C * K ^ δ := by nlinarith
  have hp₁ : 0 ≤ periodConstant ^ (3 / 2 : ℝ) * C₁ := by
    have := periodConstant_pos; positivity
  have hp₂ : 0 ≤ Real.sqrt periodConstant * C₂ := by positivity
  have hp₃ : 0 ≤ periodConstant * C₃ := by have := periodConstant_pos; positivity
  have hp₄ : 0 ≤ periodConstant ^ 3 * C₄ := by have := periodConstant_pos; positivity
  have hC₁' : periodConstant ^ (3 / 2 : ℝ) * C₁ ≤ C := by
    dsimp only [C]; linarith
  have hC₂' : Real.sqrt periodConstant * C₂ ≤ C := by
    dsimp only [C]; linarith
  have hC₃' : periodConstant * C₃ ≤ C := by
    dsimp only [C]; linarith
  have hC₄' : periodConstant ^ 3 * C₄ ≤ C := by
    dsimp only [C]; linarith
  have hs (h : ℕ) (hh : h ∈ H) : 0 < h ∧ squarefreePart h = 1 :=
    ⟨(hH h hh).1, (hH h hh).2.1⟩
  have hb₁' : periodConstant ^ (3 / 2 : ℝ) *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h) ≤
        C * K ^ δ :=
    (mul_le_mul_of_nonneg_left (hb₁ H hs) (by positivity)).trans (hC₁'.trans hCp)
  have hb₂' : Real.sqrt periodConstant *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h) ≤ C * K ^ δ :=
    (mul_le_mul_of_nonneg_left (hb₂ H hs) (Real.sqrt_nonneg _)).trans (hC₂'.trans hCp)
  have hb₃' : periodConstant *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h) ≤ C * K ^ δ := by
    calc
      _ ≤ periodConstant * (C₃ * K ^ δ) :=
        mul_le_mul_of_nonneg_left (hb₃ K hKpos H hH) periodConstant_pos.le
      _ = (periodConstant * C₃) * K ^ δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₃' (by positivity)
  have hb₄' : periodConstant ^ 3 *
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h) ≤ C * K ^ δ := by
    calc
      _ ≤ periodConstant ^ 3 * (C₄ * K ^ δ) :=
        mul_le_mul_of_nonneg_left (hb₄ K hKpos H hH) (by positivity)
      _ = (periodConstant ^ 3 * C₄) * K ^ δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₄' (by positivity)
  let a : ℝ := K * (1 / (Real.sqrt A * B) + 1 / A ^ 2)
  let b : ℝ := Real.sqrt K / A
  let d : ℝ := Real.sqrt K / B
  let e : ℝ := K ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (K / (h : ℝ)) ≤
        a * (periodConstant ^ (3 / 2 : ℝ) *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) h)) +
        b * (Real.sqrt periodConstant *
          ((h.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 h)) +
        d * (periodConstant * ((h.divisors.card : ℝ) ^ k * powerfulWeight 1 1 h)) +
        e * (periodConstant ^ 3 * ((h.divisors.card : ℝ) ^ k * powerfulWeight 3 2 h)) := by
    have hp := sixTerms_mono_period (Nat.cast_nonneg (formalCoefficientPeriodNat h))
      (period_le_radical h) hA.le hB.le (div_nonneg hKpos.le (Nat.cast_nonneg h))
    calc
      _ ≤ (h.divisors.card : ℝ) ^ k *
          (PolynomialDyadic.sixTerms (periodConstant * radical h) A B (K / (h : ℝ)) /
            Real.sqrt h) := by
        have hm := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg h))
          (pow_nonneg (Nat.cast_nonneg h.divisors.card) k)
        convert hm using 1 <;> ring
      _ = _ := by
        rw [period_majorant_normalize hKpos.le (hH h hh).1 A B]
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
    _ ≤ a * (C * K ^ δ) + b * (C * K ^ δ) + d * (C * K ^ δ) + e * (C * K ^ δ) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hb₁' ha) (mul_le_mul_of_nonneg_left hb₂' hb))
        (mul_le_mul_of_nonneg_left hb₃' hd)) (mul_le_mul_of_nonneg_left hb₄' he)
    _ = _ := by dsimp only [a, b, d, e, momentTerms]; ring

/-- The period power is extracted using c(h) K/h <= c0 K, before any
head summation. No extra h power or logarithmic factor is paid. -/
theorem weighted_sixTerms_head_sum_bound (k : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B K : ℝ, 0 < A → 0 < B → 1 ≤ K →
      ∀ H : Finset ℕ,
        (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ K) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        ((formalCoefficientPeriodNat h : ℝ) * (K / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (K / (h : ℝ))) ≤
        C * (K * A * B) ^ ε * K ^ δ * momentTerms A B K := by
  obtain ⟨C, hC, hsum⟩ := sixTerms_head_sum_bound k hδ
  refine ⟨C * periodConstant ^ ε, mul_pos hC (Real.rpow_pos_of_pos periodConstant_pos _), ?_⟩
  intro A B K hA hB hK H hH
  have hcpos : 0 < periodConstant := periodConstant_pos
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((formalCoefficientPeriodNat h : ℝ) * (K / (h : ℝ)) * A * B) ^ ε ≤
        (periodConstant * K * A * B) ^ ε := by
    apply Real.rpow_le_rpow (by positivity) _ hε
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (period_length_le (hH h hh).1 hKpos.le) hA.le) hB.le
  calc
    _ ≤ ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (periodConstant * K * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (K / (h : ℝ)) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoint h hh) (by positivity))
        (PolynomialDyadic.sixTerms_nonneg (Nat.cast_nonneg _) hA.le hB.le
          (div_nonneg hKpos.le (Nat.cast_nonneg h))))
    _ = (periodConstant * K * A * B) ^ ε *
        ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B (K / (h : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ (periodConstant * K * A * B) ^ ε * (C * K ^ δ * momentTerms A B K) :=
      mul_le_mul_of_nonneg_left (hsum A B K hA hB hK H hH) (by positivity)
    _ = _ := by
      rw [show periodConstant * K * A * B = periodConstant * (K * A * B) by ring,
        Real.mul_rpow periodConstant_pos.le (by positivity)]
      ring

end PolynomialFullHead

/-- All actual nontrivial first-polynomial tails, summed over every head.
The period epsilon and the Rankin delta remain independently selectable. -/
theorem formalPolynomialNontrivialTailAverage_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h)‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
            ((N : ℝ) * A * B) ^ ε * (N : ℝ) ^ δ * PolynomialFullHead.momentTerms A B N := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := formalHeadPolynomialAverage_full_tail_bound poisson hMS hH hε
  obtain ⟨C₁, hC₁, hsum⟩ := PolynomialFullHead.weighted_sixTerms_head_sum_bound 1 hε.le hδ
  refine ⟨S, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w A B hA hB N hN α hα
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let W : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hN1 : 1 ≤ (N : ℝ) := by
    have hn : 1 ≤ N := hN
    exact_mod_cast hn
  have hheads (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N := by
    obtain ⟨hhI, hhead⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hhI
    exact ⟨by omega, hhead, by exact_mod_cast hhN⟩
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
    _ ≤ (C₀ * W) * (C₁ * ((N : ℝ) * A * B) ^ ε * (N : ℝ) ^ δ *
        PolynomialFullHead.momentTerms A B N) :=
      mul_le_mul_of_nonneg_left (hsum A B N hApos hBpos hN1 H hheads) (mul_nonneg hC₀.le hW)
    _ = _ := by dsimp only [W]; ring

/-- All actual square tails, including every divisor-pair allocation.
The additional allocation cardinal is exactly the third divisor power. -/
theorem formalPolynomialSquareNontrivialTailAverage_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ z ∈ h.divisorsAntidiagonal,
          formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε * ((N ^ 2 : ℕ) : ℝ) ^ δ *
            PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := formalAllocationPolynomialAverage_full_tail_bound poisson hMS hH hε
  obtain ⟨C₁, hC₁, hsum⟩ := PolynomialFullHead.weighted_sixTerms_head_sum_bound 3 hε.le hδ
  refine ⟨S, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w A B hA hB N hN α hα
  let H : Finset ℕ := (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1)
  let W : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hN2 : 1 ≤ ((N ^ 2 : ℕ) : ℝ) := by
    have hn : 1 ≤ N ^ 2 := by nlinarith
    exact_mod_cast hn
  have hheads (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ (N ^ 2 : ℕ) := by
    obtain ⟨hhI, hhead⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hhI
    exact ⟨by omega, hhead, by exact_mod_cast hhN⟩
  have halloc (h : ℕ) :
      (∑ z ∈ h.divisorsAntidiagonal,
        ‖formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖) ≤
      C₀ * ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) * W *
        ((formalCoefficientPeriodNat h : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := by
    calc
      _ ≤ ∑ _z ∈ h.divisorsAntidiagonal,
          C₀ * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) * W *
            ((formalCoefficientPeriodNat h : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε *
              PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B
                (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) :=
        Finset.sum_le_sum (fun z hz => hblock w A B hA hB h z hz N hN α hα)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, divisor_pair_allocation_card]
        ring
  calc
    _ ≤ ∑ h ∈ H, ‖∑ z ∈ h.divisorsAntidiagonal,
        formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ h ∈ H, ∑ z ∈ h.divisorsAntidiagonal,
        ‖formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖ :=
      Finset.sum_le_sum (fun h _ => norm_sum_le _ _)
    _ ≤ ∑ h ∈ H, C₀ * ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) * W *
        ((formalCoefficientPeriodNat h : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := Finset.sum_le_sum (fun h _ => halloc h)
    _ = (C₀ * W) * ∑ h ∈ H, ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) *
        ((formalCoefficientPeriodNat h : ℝ) * (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε *
          PolynomialDyadic.sixTerms (formalCoefficientPeriodNat h) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ (C₀ * W) * (C₁ * (((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε *
        ((N ^ 2 : ℕ) : ℝ) ^ δ * PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left
        (hsum A B (N ^ 2 : ℕ) hApos hBpos hN2 H hheads) (mul_nonneg hC₀.le hW)
    _ = _ := by dsimp only [W]; ring

#print axioms PolynomialFullHead.periodConstant
#print axioms PolynomialFullHead.radical
#print axioms PolynomialFullHead.momentTerms
#print axioms PolynomialFullHead.periodConstant_pos
#print axioms PolynomialFullHead.radical_pos
#print axioms PolynomialFullHead.period_le_radical
#print axioms PolynomialFullHead.radical_le
#print axioms PolynomialFullHead.period_length_le
#print axioms PolynomialFullHead.momentTerms_nonneg
#print axioms PolynomialFullHead.sixTerms_mono_period
#print axioms PolynomialFullHead.rpow_three_halves
#print axioms PolynomialFullHead.length_factor
#print axioms PolynomialFullHead.sqrt_length_factor
#print axioms PolynomialFullHead.three_halves_length_factor
#print axioms PolynomialFullHead.period_majorant_normalize
#print axioms PolynomialFullHead.sixTerms_head_sum_bound
#print axioms PolynomialFullHead.weighted_sixTerms_head_sum_bound
#print axioms formalPolynomialNontrivialTailAverage_bound
#print axioms formalPolynomialSquareNontrivialTailAverage_bound

end EllipticFirstMoment
