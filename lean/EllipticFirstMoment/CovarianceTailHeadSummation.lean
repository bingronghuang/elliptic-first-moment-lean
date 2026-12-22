import EllipticFirstMoment.CovarianceTailDyadic
import EllipticFirstMoment.CovarianceTailHeadMass
import EllipticFirstMoment.CovariancePowerfulError
import EllipticFirstMoment.PolynomialFullHeadSummation

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Summing all actual covariance heads

The period contains only the radical of the powerful part. The moved
squarefree divisor is handled by the proved head-mass estimate. The four
raw terms are summed with all allocation costs, and the harmless common
upper factor ell^3 is retained for the eventual ell <= 4D^2 application.
No positive power from the moved squarefree divisor is paid.
Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace CovarianceTail

noncomputable def radical (h : ℕ) : ℝ := ((∏ p ∈ (powerfulPart h).primeFactors, p : ℕ) : ℝ)

theorem radical_pos (h : ℕ) : 0 < radical h := by
  apply Nat.cast_pos.mpr
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem radical_le {h : ℕ} (hh : 0 < h) : radical h ≤ h := by
  have hd : (∏ p ∈ (powerfulPart h).primeFactors, p) ∣ h :=
    (Nat.prod_primeFactors_dvd _).trans (primeFactorPart_dvd _ h)
  unfold radical
  exact_mod_cast Nat.le_of_dvd hh hd

theorem smallModulus_pos : (0 : ℝ) < covarianceSmallModulus := by
  norm_num [covarianceSmallModulus]

theorem period_length_le {ell h : ℕ} (hell : 0 < ell) (hh : 0 < h)
    {K : ℝ} (hK : 0 ≤ K) :
    (covarianceHeadPeriod ell (powerfulPart h) : ℝ) * (K / (h : ℝ)) ≤
      (covarianceSmallModulus : ℝ) * ell * K := by
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hc : (covarianceHeadPeriod ell (powerfulPart h) : ℝ) ≤
      (covarianceSmallModulus : ℝ) * ell * radical h := by
    simpa only [radical, Nat.cast_mul, mul_assoc] using
      (show (covarianceHeadPeriod ell (powerfulPart h) : ℝ) ≤
        (covarianceSmallModulus * (ell * ∏ p ∈ (powerfulPart h).primeFactors, p) : ℕ) by
          exact_mod_cast covarianceHeadPeriod_le_radical hell (powerfulPart h))
  calc
    _ ≤ ((covarianceSmallModulus : ℝ) * ell * (h : ℝ)) * (K / (h : ℝ)) :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left (radical_le hh)
        (by have := smallModulus_pos; positivity))) (by positivity)
    _ = _ := by field_simp [hhR.ne'] <;> ring

/-- Scaling the period by T>=1 costs at most T^3 in each of the six terms. -/
theorem sixTerms_mul_period_le {T c A B P : ℝ}
    (hT : 1 ≤ T) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    PolynomialDyadic.sixTerms (T * c) A B P ≤
      T ^ 3 * PolynomialDyadic.sixTerms c A B P := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hT15 : T ^ (3 / 2 : ℝ) ≤ T ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hT05 : Real.sqrt T ≤ T ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hT1 : T ≤ T ^ 3 := by
    calc
      T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      _ = T ^ 3 := Real.rpow_natCast T 3
  unfold PolynomialDyadic.sixTerms
  rw [Real.mul_rpow hT0 hc, Real.sqrt_mul hT0, mul_pow]
  calc
    _ ≤ T ^ 3 * c ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
        T ^ 3 * Real.sqrt c * Real.sqrt P / A + T ^ 3 * c * Real.sqrt P / B +
        (T ^ 3 * c ^ 3) * P ^ (3 / 2 : ℝ) *
          (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B)) := by
      apply add_le_add
      · apply add_le_add
        · exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT15
              (Real.rpow_nonneg hc _)) (by positivity))
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT05
                (Real.sqrt_nonneg c)) (Real.sqrt_nonneg P)) hA)
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT1 hc)
              (Real.sqrt_nonneg P)) hB
      · exact le_rfl
    _ = _ := by ring

theorem radical_sixTerms_normalize {K : ℝ} (hK : 0 ≤ K)
    {h : ℕ} (hh : 0 < h) (A B : ℝ) :
    PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ)) / Real.sqrt h =
      (K * (1 / (Real.sqrt A * B) + 1 / A ^ 2)) * covarianceTailHeadWeight (3 / 2) (3 / 2) h +
        (Real.sqrt K / A) * covarianceTailHeadWeight (1 / 2) 1 h +
        (Real.sqrt K / B) * covarianceTailHeadWeight 1 1 h +
        (K ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) *
          covarianceTailHeadWeight 3 2 h := by
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  unfold PolynomialDyadic.sixTerms
  calc
    _ = radical h ^ (3 / 2 : ℝ) * ((K / (h : ℝ)) / Real.sqrt h) *
          (1 / (Real.sqrt A * B) + 1 / A ^ 2) +
        Real.sqrt (radical h) * (Real.sqrt (K / (h : ℝ)) / Real.sqrt h) / A +
        radical h * (Real.sqrt (K / (h : ℝ)) / Real.sqrt h) / B +
        radical h ^ 3 * ((K / (h : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt h) *
          (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B)) := by ring
    _ = _ := by
      rw [PolynomialFullHead.length_factor hhR, PolynomialFullHead.sqrt_length_factor hhR hK,
        PolynomialFullHead.three_halves_length_factor hhR hK]
      dsimp only [covarianceTailHeadWeight, radical]
      simp only [Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_one, Real.sqrt_eq_rpow]
      ring

theorem radical_sixTerms_head_sum_bound (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℕ, 0 < ell → ∀ A B K : ℝ,
      0 < A → 0 < B → 0 < K → ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h ∣ ell ∧ (h : ℝ) ≤ K) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ))) ≤
        C * (ell : ℝ) ^ η * K ^ η * PolynomialFullHead.momentTerms A B K := by
  obtain ⟨C₁, hC₁, hs₁⟩ := covariance_tail_head_mass_bound k
    (u := 3 / 2) (v := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hη
  obtain ⟨C₂, hC₂, hs₂⟩ := covariance_tail_head_mass_bound k
    (u := 1 / 2) (v := 1) (by norm_num) (by norm_num) (by norm_num) hη
  obtain ⟨C₃, hC₃, hs₃⟩ := covariance_tail_head_mass_bound k
    (u := 1) (v := 1) (by norm_num) (by norm_num) (by norm_num) hη
  obtain ⟨C₄, hC₄, hs₄⟩ := covariance_tail_head_mass_bound k
    (u := 3) (v := 2) (by norm_num) (by norm_num) (by norm_num) hη
  let C := C₁ + C₂ + C₃ + C₄
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ell hell A B K hA hB hK H hH
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith
  have hC₄C : C₄ ≤ C := by dsimp only [C]; linarith
  let a := K * (1 / (Real.sqrt A * B) + 1 / A ^ 2)
  let b := Real.sqrt K / A
  let c := Real.sqrt K / B
  let d := K ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hs (u v C' : ℝ) (hC' : C' ≤ C)
      (ht : (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight u v h) ≤
        C' * (ell : ℝ) ^ η * K ^ η) :
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight u v h) ≤
        C * (ell : ℝ) ^ η * K ^ η := ht.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
  calc
    _ = a * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight (3 / 2) (3 / 2) h) +
        b * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight (1 / 2) 1 h) +
        c * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight 1 1 h) +
        d * (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight 3 2 h) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      have he := radical_sixTerms_normalize hK.le (hH h hh).1 A B
      calc
        _ = (h.divisors.card : ℝ) ^ k *
            (PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ)) / Real.sqrt h) := by ring
        _ = _ := by rw [he]; dsimp only [a, b, c, d]; ring
    _ ≤ a * (C * (ell : ℝ) ^ η * K ^ η) + b * (C * (ell : ℝ) ^ η * K ^ η) +
        c * (C * (ell : ℝ) ^ η * K ^ η) + d * (C * (ell : ℝ) ^ η * K ^ η) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hs _ _ _ hC₁C (hs₁ ell hell K hK H hH)) ha)
        (mul_le_mul_of_nonneg_left (hs _ _ _ hC₂C (hs₂ ell hell K hK H hH)) hb))
        (mul_le_mul_of_nonneg_left (hs _ _ _ hC₃C (hs₃ ell hell K hK H hH)) hc))
        (mul_le_mul_of_nonneg_left (hs _ _ _ hC₄C (hs₄ ell hell K hK H hH)) hd)
    _ = _ := by dsimp only [a, b, c, d, PolynomialFullHead.momentTerms]; ring

/-- All period powers, all allocations, and every moved divisor are
summed. The ell^3 common bound suffices for the paper's D^8 endpoint. -/
theorem weighted_sixTerms_head_sum_bound (k : ℕ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℕ, 0 < ell → ∀ A B K : ℝ,
      0 < A → 0 < B → 0 < K → ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h ∣ ell ∧ (h : ℝ) ≤ K) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) * (K / (h : ℝ)) * A * B) ^ ε) *
        PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B (K / (h : ℝ))) ≤
        C * ((ell : ℝ) * K * A * B) ^ ε * (ell : ℝ) ^ (3 + η) * K ^ η *
          PolynomialFullHead.momentTerms A B K := by
  obtain ⟨C₀, hC₀, hsum⟩ := radical_sixTerms_head_sum_bound k hη
  let C := (covarianceSmallModulus : ℝ) ^ ε * (covarianceSmallModulus : ℝ) ^ 3 * C₀
  refine ⟨C, by dsimp only [C]; have := smallModulus_pos; positivity, ?_⟩
  intro ell hell A B K hA hB hK H hH
  let T : ℝ := (covarianceSmallModulus : ℝ) * ell
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hT : 1 ≤ T := by
    have hell1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
    dsimp only [T]
    norm_num [covarianceSmallModulus]
    nlinarith
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) * (K / (h : ℝ)) * A * B) ^ ε) *
        PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B (K / (h : ℝ)) ≤
      ((covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε * T ^ 3) *
        (((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ))) := by
    have hh0 := (hH h hh).1
    have hL : 0 ≤ K / (h : ℝ) := by positivity
    have hpow : (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) *
        (K / (h : ℝ)) * A * B) ^ ε) ≤
        (covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε := by
      calc
        _ ≤ ((covarianceSmallModulus : ℝ) * ell * K * A * B) ^ ε :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (period_length_le hell hh0 hK.le) hA.le) hB.le) hε
        _ = _ := by
          rw [show (covarianceSmallModulus : ℝ) * ell * K * A * B =
            (covarianceSmallModulus : ℝ) * ((ell : ℝ) * K * A * B) by ring,
            Real.mul_rpow smallModulus_pos.le (by positivity)]
    have hc : (covarianceHeadPeriod ell (powerfulPart h) : ℝ) ≤ T * radical h := by
      simpa only [T, radical, Nat.cast_mul, mul_assoc] using
        (show (covarianceHeadPeriod ell (powerfulPart h) : ℝ) ≤
          (covarianceSmallModulus * (ell * ∏ p ∈ (powerfulPart h).primeFactors, p) : ℕ) by
            exact_mod_cast covarianceHeadPeriod_le_radical hell (powerfulPart h))
    have hs := (PolynomialFullHead.sixTerms_mono_period (Nat.cast_nonneg _) hc hA.le hB.le hL).trans
      (sixTerms_mul_period_le hT (radical_pos h).le hA.le hB.le hL)
    calc
      _ ≤ ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          ((covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε) *
          (T ^ 3 * PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hs
          (PolynomialDyadic.sixTerms_nonneg (Nat.cast_nonneg _) hA.le hB.le hL) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ H,
        ((covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε * T ^ 3) *
          (((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
            PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ))) := Finset.sum_le_sum hpoint
    _ = ((covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε * T ^ 3) *
        ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          PolynomialDyadic.sixTerms (radical h) A B (K / (h : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((covarianceSmallModulus : ℝ) ^ ε * ((ell : ℝ) * K * A * B) ^ ε * T ^ 3) *
        (C₀ * (ell : ℝ) ^ η * K ^ η * PolynomialFullHead.momentTerms A B K) :=
      mul_le_mul_of_nonneg_left (hsum ell hell A B K hA hB hK H hH)
        (by have := smallModulus_pos; have := zero_le_one.trans hT; positivity)
    _ = _ := by
      rw [Real.rpow_add hellR, show (ell : ℝ) ^ (3 : ℝ) = (ell : ℝ) ^ (3 : ℕ) from
        Real.rpow_natCast (ell : ℝ) 3]
      dsimp only [C, T]
      ring

end CovarianceTail

/-- The entire nontrivial-squarefree branch of the original covariance
pair average. All heads, allocations, lattice points and tail lengths
have been summed; no mean-value estimate occurs among the hypotheses. -/
theorem covariance_nontrivial_tail_average_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ ell q g N d₁ d₂ : ℕ, Squarefree ell → ell.Coprime 6 →
      Squarefree q → Squarefree g → (∀ p ∈ q.primeFactors, 3 < p) →
      (∀ p ∈ g.primeFactors, 3 < p) → q ∣ ell → g ∣ ell → 0 < N →
      ∀ β bcoef : ℕ → ℂ, ‖bcoef d₁‖ ≤ 1 → ‖bcoef d₂‖ ≤ 1 → (∀ n, ‖β n‖ ≤ 1) →
      ‖(∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if ¬ squarefreePart (m * n) ∣ ell then
            covarianceComplexPairWeight β bcoef d₁ d₂ m n *
              (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) else 0)) / ((A * B : ℝ) : ℂ)‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((ell : ℝ) * ((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε *
          (ell : ℝ) ^ (3 + η) * ((N ^ 2 : ℕ) : ℝ) ^ η *
          PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := covarianceAllocatedTailAverage_all_lengths_bound poisson hMS hH hε
  obtain ⟨C₁, hC₁, hsum⟩ := CovarianceTail.weighted_sixTerms_head_sum_bound 3 hε.le hη
  refine ⟨S, C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro w A B hA hB ell q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell hN
    β bcoef hb₁ hb₂ hβ
  have hell := Nat.pos_of_ne_zero hellsf.ne_zero
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hK : (0 : ℝ) < (N ^ 2 : ℕ) := Nat.cast_pos.mpr (pow_pos hN _)
  let H := (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h ∣ ell)
  let W : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let R := covarianceTailIndices ell (N ^ 2)
  have hW : 0 ≤ W := apply_nonneg _ _
  have hheads (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h ∣ ell ∧ (h : ℝ) ≤ (N ^ 2 : ℕ) := by
    obtain ⟨hI, hhead⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh0, hhK⟩ := Finset.mem_Icc.mp hI
    exact ⟨hh0, hhead, by exact_mod_cast hhK⟩
  have halloc (h : ℕ) (hh : h ∈ H) :
      (∑ z ∈ h.divisorsAntidiagonal,
        ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z (R h)‖) ≤
        C₀ * ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) * W *
          (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) *
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε) *
          PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := by
    calc
      _ ≤ ∑ _z ∈ h.divisorsAntidiagonal,
          C₀ * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) * W *
            (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) *
              (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε) *
            PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B
              (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := by
        apply Finset.sum_le_sum
        intro z hz
        apply hblock w A B _ hA hB (div_pos hK (Nat.cast_pos.mpr (hheads h hh).1))
          ell h q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell (hheads h hh).2.1
          z hz β bcoef hb₁ hb₂ hβ (R h)
        · intro r hr
          have hs := covarianceTailIndices_spec hr
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
        · exact fun r hr => covarianceTailIndices_length ell (N ^ 2) (hheads h hh).1 hr
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, divisor_pair_allocation_card]
        ring
  rw [covariance_tail_pair_average_eq_allocated hH w A B hApos hBpos]
  calc
    _ ≤ ∑ h ∈ H, ∑ z ∈ h.divisorsAntidiagonal,
        ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z (R h)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => norm_sum_le _ _))
    _ ≤ ∑ h ∈ H,
        C₀ * ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) * W *
          (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) *
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε) *
          PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := Finset.sum_le_sum halloc
    _ = (C₀ * W) * ∑ h ∈ H,
        ((h.divisors.card : ℝ) ^ 3 / Real.sqrt h) *
          (((covarianceHeadPeriod ell (powerfulPart h) : ℝ) *
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) * A * B) ^ ε) *
          PolynomialDyadic.sixTerms (covarianceHeadPeriod ell (powerfulPart h)) A B
            (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ (C₀ * W) *
        (C₁ * ((ell : ℝ) * ((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε *
          (ell : ℝ) ^ (3 + η) * ((N ^ 2 : ℕ) : ℝ) ^ η *
          PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (hsum ell hell A B (N ^ 2 : ℕ) hApos hBpos hK H hheads)
        (mul_nonneg hC₀.le hW)
    _ = _ := by dsimp only [W]; ring

#print axioms CovarianceTail.radical
#print axioms CovarianceTail.radical_pos
#print axioms CovarianceTail.radical_le
#print axioms CovarianceTail.smallModulus_pos
#print axioms CovarianceTail.period_length_le
#print axioms CovarianceTail.sixTerms_mul_period_le
#print axioms CovarianceTail.radical_sixTerms_normalize
#print axioms CovarianceTail.radical_sixTerms_head_sum_bound
#print axioms CovarianceTail.weighted_sixTerms_head_sum_bound
#print axioms covariance_nontrivial_tail_average_bound

end EllipticFirstMoment
