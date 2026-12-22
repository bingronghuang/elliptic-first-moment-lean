import EllipticFirstMoment.PolynomialFullMoments
import EllipticFirstMoment.FourierTwoScaling

set_option autoImplicit false

/-!
# Actual polynomial moments at the paper's height scales

The fixed rescaling of the Schwartz weight replaces the original scales
(X/4)^(1/3), sqrt(X/27) by X^(1/3), sqrt X. The normalized average picks
up exactly 4^(1/3) sqrt 27, including when either original scale is below
one. Thus every real X >= 2 is treated by the same actual moment theorem.

The constants may depend on the fixed weight but precede X, N and every
common coefficient sequence. No real cutoff, deletion or subset claim is
made here. This development source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace PolynomialHeight

/-- An identity of the actual normalized lattice sums. No interchange or
convergence assumption is needed for this pointwise change of the weight. -/
theorem model_average_rescale (w : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (A B : ℝ) (F : ℤ × ℤ → ℂ) :
    (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / (A / c), (n.2 : ℝ) / (B / d)) * F n) /
        (((A / c) * (B / d) : ℝ) : ℂ) =
      ((c * d : ℝ) : ℂ) *
        ((∑' n : ℤ × ℤ, scaledSchwartzTwo w c d hc hd
          ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * F n) / ((A * B : ℝ) : ℂ)) := by
  have he (x y z : ℝ) : x / (y / z) = z * (x / y) := by
    rw [div_div_eq_mul_div]
    ring
  simp_rw [he, scaledSchwartzTwo_apply]
  have hden : (((A / c) * (B / d) : ℝ) : ℂ) =
      ((A * B : ℝ) : ℂ) / ((c * d : ℝ) : ℂ) := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hden, div_div_eq_mul_div]
  ring

theorem canonical_scales {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ X ^ (1 / 3 : ℝ) ∧ 1 ≤ Real.sqrt X ∧
      X ^ (1 / 3 : ℝ) * Real.sqrt X ≤ X := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  refine ⟨Real.one_le_rpow hX (by norm_num), ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hX (by norm_num)
  · calc
      _ = X ^ ((1 / 3 : ℝ) + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add hXpos]
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X := Real.rpow_one X

theorem canonical_scale_power_le {X η : ℝ} (hX : 1 ≤ X) (hη : 0 ≤ η) (N : ℕ) :
    ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η ≤ (X * (N : ℝ)) ^ η := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hs := canonical_scales hX
  apply Real.rpow_le_rpow (by positivity) _ hη
  calc
    _ = (N : ℝ) * (X ^ (1 / 3 : ℝ) * Real.sqrt X) := by ring
    _ ≤ (N : ℝ) * X := mul_le_mul_of_nonneg_left hs.2.2 (Nat.cast_nonneg N)
    _ = _ := mul_comm _ _

theorem momentTerms_at_height {X : ℝ} (hX : 0 < X) (K : ℝ) :
    PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) K =
      2 * X ^ (-(2 / 3 : ℝ)) * K + X ^ (-(1 / 3 : ℝ)) * Real.sqrt K +
        X ^ (-(1 / 2 : ℝ)) * Real.sqrt K +
          2 * X ^ (-(7 / 6 : ℝ)) * K ^ (3 / 2 : ℝ) := by
  have hroot : Real.sqrt (X ^ (1 / 3 : ℝ)) = X ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le]
    congr 1 <;> norm_num
  have hsquare : (X ^ (1 / 3 : ℝ)) ^ 2 = X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hX.le]
    norm_num
  have hden₁ : Real.sqrt (X ^ (1 / 3 : ℝ)) * Real.sqrt X = X ^ (2 / 3 : ℝ) := by
    rw [hroot, Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    congr 1 <;> norm_num
  have hden₂ : Real.sqrt (X ^ (1 / 3 : ℝ)) * (Real.sqrt X) ^ 2 = X ^ (7 / 6 : ℝ) := by
    rw [hroot, Real.sq_sqrt hX.le]
    convert (Real.rpow_add hX (1 / 6) 1).symm using 1 <;> norm_num
  have hden₃ : (X ^ (1 / 3 : ℝ)) ^ 2 * Real.sqrt X = X ^ (7 / 6 : ℝ) := by
    rw [hsquare, Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    congr 1 <;> norm_num
  unfold PolynomialFullHead.momentTerms
  rw [hden₁, hden₂, hden₃, hsquare]
  simp only [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hX.le]
  ring

theorem momentTerms_le_height {X : ℝ} (hX : 1 ≤ X) (K : ℝ) :
    1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) K ≤
      2 * (1 + X ^ (-(2 / 3 : ℝ)) * K + X ^ (-(1 / 3 : ℝ)) * Real.sqrt K +
        X ^ (-(7 / 6 : ℝ)) * K ^ (3 / 2 : ℝ)) := by
  rw [momentTerms_at_height (zero_lt_one.trans_le hX)]
  have haxis : X ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have haxis' := mul_le_mul_of_nonneg_right haxis (Real.sqrt_nonneg K)
  nlinarith

theorem square_height_shape {X : ℝ} (N : ℕ) :
    1 + X ^ (-(2 / 3 : ℝ)) * ((N ^ 2 : ℕ) : ℝ) +
        X ^ (-(1 / 3 : ℝ)) * Real.sqrt ((N ^ 2 : ℕ) : ℝ) +
          X ^ (-(7 / 6 : ℝ)) * (((N ^ 2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
      1 + X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ 2 +
        X ^ (-(1 / 3 : ℝ)) * N + X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ 3 := by
  have hpow : (((N ^ 2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 3 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
    norm_num only [Nat.cast_ofNat] <;> norm_num
  rw [hpow, Nat.cast_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]

end PolynomialHeight

theorem formalPolynomialAverage_diagonal_rescale (w : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialAverage w (A / c) (B / d) N α =
      ((c * d : ℝ) : ℂ) * formalPolynomialAverage (scaledSchwartzTwo w c d hc hd) A B N α :=
  PolynomialHeight.model_average_rescale w c d hc hd A B
    (fun n => formalWeightedPolynomial n.1 n.2 N α)

theorem formalPolynomialSquareAverage_diagonal_rescale (w : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialSquareAverage w (A / c) (B / d) N α =
      ((c * d : ℝ) : ℂ) *
        formalPolynomialSquareAverage (scaledSchwartzTwo w c d hc hd) A B N α :=
  PolynomialHeight.model_average_rescale w c d hc hd A B
    (fun n => ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ))

/-- The first actual polynomial moment at the paper's scales, including
the full range X >= 2. The constant is independent of X, N and alpha. -/
theorem formalPolynomialAverage_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) (w : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) N α‖ ≤
        C * (X * (N : ℝ)) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * N + X ^ (-(1 / 3 : ℝ)) * Real.sqrt N +
            X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  let c : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := Real.sqrt 27
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  let w' : 𝓢(ℝ × ℝ, ℂ) := scaledSchwartzTwo w c d hc hd
  obtain ⟨S, C₀, hC₀, hfull⟩ := formalPolynomialAverage_moment_bound poisson hMS hH hη
  let M : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w'
  have hM : 0 ≤ M := apply_nonneg _ _
  let D : ℝ := c * d * C₀ * (M + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D * 2, mul_pos hD (by norm_num), ?_⟩
  intro X hX N hN α hα
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hs := PolynomialHeight.canonical_scales hX1
  have hApos : 0 < X ^ (1 / 3 : ℝ) := zero_lt_one.trans_le hs.1
  have hBpos : 0 < Real.sqrt X := zero_lt_one.trans_le hs.2.1
  have hAscale : (X / 4) ^ (1 / 3 : ℝ) = X ^ (1 / 3 : ℝ) / c := by
    dsimp only [c]
    exact Real.div_rpow hXpos.le (by norm_num) _
  have hBscale : Real.sqrt (X / 27) = Real.sqrt X / d := by
    dsimp only [d]
    exact Real.sqrt_div hXpos.le _
  have hb := hfull w' (X ^ (1 / 3 : ℝ)) (Real.sqrt X) hs.1 hs.2.1 N hN α hα
  have hpow := PolynomialHeight.canonical_scale_power_le hX1 hη.le N
  have hshape := PolynomialHeight.momentTerms_le_height hX1 (N : ℝ)
  have hT : 0 ≤ 1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N :=
    add_nonneg zero_le_one (PolynomialFullHead.momentTerms_nonneg hApos.le hBpos.le (Nat.cast_nonneg N))
  have hcoef : c * d * C₀ * M ≤ D := by
    dsimp only [D]
    exact mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity)
  have hscale : (c * d * C₀ * M) *
      ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η ≤ D * (X * (N : ℝ)) ^ η :=
    mul_le_mul hcoef hpow (by positivity) hD.le
  rw [hAscale, hBscale,
    formalPolynomialAverage_diagonal_rescale w c d hc hd,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hc hd)]
  calc
    _ ≤ (c * d) * (C₀ * M * ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η *
        (1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N)) :=
      mul_le_mul_of_nonneg_left hb (mul_pos hc hd).le
    _ = ((c * d * C₀ * M) * ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η) *
        (1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N) := by ring
    _ ≤ (D * (X * (N : ℝ)) ^ η) *
        (2 * (1 + X ^ (-(2 / 3 : ℝ)) * N + X ^ (-(1 / 3 : ℝ)) * Real.sqrt N +
          X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ))) :=
      mul_le_mul hscale hshape hT (by positivity)
    _ = _ := by ring

/-- The actual square moment at the paper's scales, with the original
two cutoffs and arbitrary common coefficient phases retained. -/
theorem formalPolynomialSquareAverage_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) (w : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareAverage w ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) N α‖ ≤
        C * (X * (N : ℝ)) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ 2 + X ^ (-(1 / 3 : ℝ)) * N +
            X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ 3) := by
  let c : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := Real.sqrt 27
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  let w' : 𝓢(ℝ × ℝ, ℂ) := scaledSchwartzTwo w c d hc hd
  obtain ⟨S, C₀, hC₀, hfull⟩ := formalPolynomialSquareAverage_moment_bound poisson hMS hH hη
  let M : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w'
  have hM : 0 ≤ M := apply_nonneg _ _
  let D : ℝ := c * d * C₀ * (M + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D * 2, mul_pos hD (by norm_num), ?_⟩
  intro X hX N hN α hα
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hs := PolynomialHeight.canonical_scales hX1
  have hApos : 0 < X ^ (1 / 3 : ℝ) := zero_lt_one.trans_le hs.1
  have hBpos : 0 < Real.sqrt X := zero_lt_one.trans_le hs.2.1
  have hAscale : (X / 4) ^ (1 / 3 : ℝ) = X ^ (1 / 3 : ℝ) / c := by
    dsimp only [c]
    exact Real.div_rpow hXpos.le (by norm_num) _
  have hBscale : Real.sqrt (X / 27) = Real.sqrt X / d := by
    dsimp only [d]
    exact Real.sqrt_div hXpos.le _
  have hb := hfull w' (X ^ (1 / 3 : ℝ)) (Real.sqrt X) hs.1 hs.2.1 N hN α hα
  have hpow := PolynomialHeight.canonical_scale_power_le hX1 hη.le N
  have hshape := PolynomialHeight.momentTerms_le_height hX1 ((N ^ 2 : ℕ) : ℝ)
  rw [PolynomialHeight.square_height_shape N] at hshape
  have hT : 0 ≤ 1 + PolynomialFullHead.momentTerms
      (X ^ (1 / 3 : ℝ)) (Real.sqrt X) (N ^ 2 : ℕ) :=
    add_nonneg zero_le_one (PolynomialFullHead.momentTerms_nonneg hApos.le hBpos.le (Nat.cast_nonneg _))
  have hcoef : c * d * C₀ * M ≤ D := by
    dsimp only [D]
    exact mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity)
  have hscale : (c * d * C₀ * M) *
      ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η ≤ D * (X * (N : ℝ)) ^ η :=
    mul_le_mul hcoef hpow (by positivity) hD.le
  rw [hAscale, hBscale,
    formalPolynomialSquareAverage_diagonal_rescale w c d hc hd,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hc hd)]
  calc
    _ ≤ (c * d) * (C₀ * M * ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η *
        (1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) (N ^ 2 : ℕ))) :=
      mul_le_mul_of_nonneg_left hb (mul_pos hc hd).le
    _ = ((c * d * C₀ * M) * ((N : ℝ) * X ^ (1 / 3 : ℝ) * Real.sqrt X) ^ η) *
        (1 + PolynomialFullHead.momentTerms (X ^ (1 / 3 : ℝ)) (Real.sqrt X) (N ^ 2 : ℕ)) := by ring
    _ ≤ (D * (X * (N : ℝ)) ^ η) *
        (2 * (1 + X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ 2 + X ^ (-(1 / 3 : ℝ)) * N +
          X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ 3)) :=
      mul_le_mul hscale hshape hT (by positivity)
    _ = _ := by ring

#print axioms PolynomialHeight.model_average_rescale
#print axioms PolynomialHeight.canonical_scales
#print axioms PolynomialHeight.canonical_scale_power_le
#print axioms PolynomialHeight.momentTerms_at_height
#print axioms PolynomialHeight.momentTerms_le_height
#print axioms PolynomialHeight.square_height_shape
#print axioms formalPolynomialAverage_diagonal_rescale
#print axioms formalPolynomialSquareAverage_diagonal_rescale
#print axioms formalPolynomialAverage_height_bound
#print axioms formalPolynomialSquareAverage_height_bound

end EllipticFirstMoment
