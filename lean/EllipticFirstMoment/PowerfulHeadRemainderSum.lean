import EllipticFirstMoment.PowerfulHeadRowAverage

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# Summing the actual row-zero remainders over complete heads

The precise period is bounded by c0*d*rad(powerfulPart h). The u=1,2
head masses then give d*N^(1/2+eta)/B+d^2*N^(1+eta)/(AB). The second
term records the use of two-dimensional Poisson after row subtraction.
All original complex head coefficients and Jacobi twists are retained.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem primeTwistedHeadRemainder_le_mass (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : 0 < h) (hr : squarefreePart h = 1)
    {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖(b * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
      firstHeadRemainderAverage w A B h d‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
        ((4 * covarianceSmallModulus * d / B) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
          (8 * (covarianceSmallModulus : ℝ) ^ 2 * (d : ℝ) ^ 2 / (A * B)) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let c := covarianceHeadPeriod d (powerfulPart h)
  let R : ℝ := ((∏ p ∈ (powerfulPart h).primeFactors, p : ℕ) : ℝ)
  let T : ℝ := (h.divisors.card : ℝ)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hc : (c : ℝ) ≤ (covarianceSmallModulus : ℝ) * d * R := by
    have hcN : c ≤ covarianceSmallModulus * d * ∏ p ∈ (powerfulPart h).primeFactors, p := by
      simpa only [mul_assoc] using covarianceHeadPeriod_le_radical hd.pos (powerfulPart h)
    dsimp only [R]
    exact_mod_cast hcN
  have hc2 : (c : ℝ) ^ 2 ≤ ((covarianceSmallModulus : ℝ) * d * R) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) hc 2
  have hshape : 2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B) ≤
      2 * ((covarianceSmallModulus : ℝ) * d * R) / B +
        4 * ((covarianceSmallModulus : ℝ) * d * R) ^ 2 / (A * B) := by
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hB.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by norm_num))
        (mul_pos hA hB).le)
  have hχ : ‖(jacobiSym (h : ℤ) d : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (h : ℤ) d with he | he | he <;> rw [he] <;> norm_num
  have hα : ‖b * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)‖ ≤
      1 / Real.sqrt h := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul hb hχ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (Real.sqrt_nonneg _)
  have herror : ‖firstHeadRemainderAverage w A B h d‖ ≤
      M * (2 * T) * (2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B)) :=
    firstHeadRemainderAverage_bound poisson hH w hA hB hd hd3 hh.ne' hr
  rw [norm_mul]
  calc
    _ ≤ (1 / Real.sqrt h) *
        (M * (2 * T) * (2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B))) :=
      mul_le_mul hα herror (norm_nonneg _) (by positivity)
    _ ≤ (1 / Real.sqrt h) * (M * (2 * T) *
        (2 * ((covarianceSmallModulus : ℝ) * d * R) / B +
          4 * ((covarianceSmallModulus : ℝ) * d * R) ^ 2 / (A * B))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshape (by positivity)) (by positivity)
    _ = _ := by
      simp only [covariancePowerfulIndexWeight, Real.rpow_one, Real.rpow_two]
      dsimp only [M, T, R]
      ring

theorem primeTwistedHeadRemainder_sum_bound
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ d : ℕ, ∀ hd : d.Prime, 3 < d →
      ∀ A B N : ℝ, 0 < A → 0 < B → 0 < N →
      ∀ β : ℕ → ℂ, ∀ H : Finset ℕ,
      (∀ h ∈ H, ‖β h‖ ≤ 1) →
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N) →
      ‖∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRemainderAverage w A B h d‖ ≤
        C * (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((d : ℝ) * N ^ (1 / 2 + η) / B +
            (d : ℝ) ^ 2 * N ^ (1 + η) / (A * B)) := by
  obtain ⟨V, C₀, hC₀, hfourier⟩ := fourierTwo_input_seminorm_bound 4 0
  obtain ⟨C₁, hC₁, hmass₁⟩ := first_head_completion_mass (u := 1) (by norm_num) hη
  obtain ⟨C₂, hC₂, hmass₂⟩ := first_head_completion_mass (u := 2) (by norm_num) hη
  let K₁ : ℝ := 64 * C₀ * covarianceSmallModulus * C₁
  let K₂ : ℝ := 128 * C₀ * (covarianceSmallModulus : ℝ) ^ 2 * C₂
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨V, K₁ + K₂ + 1, by positivity, ?_⟩
  intro w d hd hd3 A B N hA hB hN β H hβ hheads
  let W : ℝ := (V.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let a : ℝ := 4 * covarianceSmallModulus * d / B
  let c : ℝ := 8 * (covarianceSmallModulus : ℝ) ^ 2 * (d : ℝ) ^ 2 / (A * B)
  have hW : 0 ≤ W := apply_nonneg _ _
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hMle : M ≤ 16 * C₀ * W := by
    simpa only [M, W, mul_assoc] using
      mul_le_mul_of_nonneg_left (hfourier w) (by norm_num : (0 : ℝ) ≤ 16)
  have hmass₁' : (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) ≤
      C₁ * N ^ (1 / 2 + η) := hmass₁ N hN H hheads
  have hmass₂' : (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h) ≤
      C₂ * N ^ (1 + η) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmass₂ N hN H hheads
  calc
    _ ≤ ∑ h ∈ H, ‖(β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRemainderAverage w A B h d‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, M * (a * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) :=
      Finset.sum_le_sum (fun h hh => primeTwistedHeadRemainder_le_mass
        poisson hH w hA hB hd hd3 (hheads h hh).1 (hheads h hh).2.1 (hβ h hh))
    _ = M * (a * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * (a * (C₁ * N ^ (1 / 2 + η)) + c * (C₂ * N ^ (1 + η))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hmass₁' ha) (mul_le_mul_of_nonneg_left hmass₂' hc)) hM
    _ ≤ (16 * C₀ * W) * (a * (C₁ * N ^ (1 / 2 + η)) + c * (C₂ * N ^ (1 + η))) :=
      mul_le_mul_of_nonneg_right hMle (by positivity)
    _ = W * (K₁ * ((d : ℝ) * N ^ (1 / 2 + η) / B) +
        K₂ * ((d : ℝ) ^ 2 * N ^ (1 + η) / (A * B))) := by
      dsimp only [a, c, K₁, K₂]
      ring
    _ ≤ W * ((K₁ + K₂ + 1) * ((d : ℝ) * N ^ (1 / 2 + η) / B) +
        (K₁ + K₂ + 1) * ((d : ℝ) ^ 2 * N ^ (1 + η) / (A * B))) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by dsimp only [W]; ring

#print axioms primeTwistedHeadRemainder_le_mass
#print axioms primeTwistedHeadRemainder_sum_bound

end EllipticFirstMoment
