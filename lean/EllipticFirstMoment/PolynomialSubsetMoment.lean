import EllipticFirstMoment.PolynomialHeightMoments
import EllipticFirstMoment.PolynomialLatticeReindex
import EllipticFirstMoment.PolynomialRealCutoff

set_option autoImplicit false

/-!
# The actual polynomial square moment on any finite set of integer models

The complex full-lattice average is identified with the nonnegative real
square sum when the Schwartz weight is real and nonnegative. Absolute
summability comes from the proved actual lattice bound, before finite-set
monotonicity is applied. The resulting subset estimate has the paper's
height scales and its complete square-moment error terms.

The subset is arbitrary and no compact support is required. Integer and
real sharp cutoffs use the same constant, which precedes the height,
length, common coefficients and subset. Only the three named classical
inputs of the full moment remain. This source awaits root-controlled
compilation and its axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The real part of the actual weighted square summand is summable. This
uses the proved Schwartz lattice summability and not a moment hypothesis. -/
theorem formalWeightedPolynomial_square_real_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    Summable (fun n : ℤ × ℤ =>
      (w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)).re *
        ‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2) := by
  have hs := formalWeightedPolynomial_square_lattice_summable hH w A B hA hB N α
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using (Complex.hasSum_re hs.hasSum).summable

/-- The original complex average is exactly the real square sum divided
by AB, embedded in the complex numbers. The same models and coefficients
occur on both sides. -/
theorem formalPolynomialSquareAverage_eq_ofReal_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialSquareAverage w A B N α =
      (((∑' n : ℤ × ℤ, (w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)).re *
        ‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2) / (A * B) : ℝ) : ℂ) := by
  unfold formalPolynomialSquareAverage
  rw [Complex.ofReal_div, Complex.ofReal_tsum]
  apply congrArg (fun z : ℂ => z / ((A * B : ℝ) : ℂ))
  apply tsum_congr
  intro n
  rw [Complex.ofReal_mul, ← hw]

/-- For a nonnegative real Schwartz weight the norm of the full complex
average equals the actual nonnegative normalized real square sum. -/
theorem formalPolynomialSquareAverage_norm_eq_real_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    ‖formalPolynomialSquareAverage w A B N α‖ =
      (∑' n : ℤ × ℤ, (w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)).re *
        ‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2) / (A * B) := by
  rw [formalPolynomialSquareAverage_eq_ofReal_tsum w hw A B N α]
  exact Complex.norm_of_nonneg (div_nonneg
    (tsum_nonneg (fun n => mul_nonneg (hw0 _) (sq_nonneg _))) (mul_pos hA hB).le)

/-- Every finite set of actual integer models has square mass at most
the full-lattice average. The real series is proved summable here. -/
theorem formalPolynomialSquareSubsetAverage_le_full
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (N : ℕ) (α : ℕ → ℂ) (S : Finset (ℤ × ℤ)) :
    (∑ n ∈ S, (w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)).re *
      ‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2) / (A * B) ≤
        ‖formalPolynomialSquareAverage w A B N α‖ := by
  have hs := formalWeightedPolynomial_square_real_lattice_summable hH w A B hA hB N α
  rw [formalPolynomialSquareAverage_norm_eq_real_tsum w hw hw0 A B hA hB N α]
  exact div_le_div_of_nonneg_right
    (hs.sum_le_tsum S (fun n _ => mul_nonneg (hw0 _) (sq_nonneg _))) (mul_pos hA hB).le

/-- The paper's complete height square-moment bound on an arbitrary
finite subset of the actual model lattice. No support restriction or
additional subset estimate is assumed, and C precedes all varying data. -/
theorem formalPolynomialSquareSubsetAverage_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ S : Finset (ℤ × ℤ),
      (∑ n ∈ S,
        (w ((n.1 : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (n.2 : ℝ) / Real.sqrt (X / 27))).re *
          ‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2) /
        (((X / 4) ^ (1 / 3 : ℝ)) * Real.sqrt (X / 27)) ≤
          C * (X * (N : ℝ)) ^ η *
            (1 + X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ 2 + X ^ (-(1 / 3 : ℝ)) * N +
              X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ 3) := by
  obtain ⟨C, hC, hfull⟩ := formalPolynomialSquareAverage_height_bound poisson hMS hH hη w
  refine ⟨C, hC, ?_⟩
  intro X hX N hN α hα S
  have hXpos : 0 < X := by linarith
  have hA : 0 < (X / 4) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos hXpos (by norm_num)) _
  have hB : 0 < Real.sqrt (X / 27) :=
    Real.sqrt_pos.mpr (div_pos hXpos (by norm_num))
  exact (formalPolynomialSquareSubsetAverage_le_full hH w hw hw0
    ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) hA hB N α S).trans
      (hfull X hX N hN α hα)

/-- The same actual finite-subset estimate for every real cutoff M >= 2.
The floor is the exact sharp cutoff from `formalWeightedPolynomial_real_cutoff`;
only the upper-bound expression is enlarged from floor(M) to M. -/
theorem formalPolynomialSquareSubsetAverage_real_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ M : ℝ, 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ S : Finset (ℤ × ℤ),
      (∑ n ∈ S,
        (w ((n.1 : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (n.2 : ℝ) / Real.sqrt (X / 27))).re *
          ‖formalWeightedPolynomial n.1 n.2 ⌊M⌋₊ α‖ ^ 2) /
        (((X / 4) ^ (1 / 3 : ℝ)) * Real.sqrt (X / 27)) ≤
          C * (X * M) ^ η *
            (1 + X ^ (-(2 / 3 : ℝ)) * M ^ 2 + X ^ (-(1 / 3 : ℝ)) * M +
              X ^ (-(7 / 6 : ℝ)) * M ^ 3) := by
  obtain ⟨C, hC, hsubset⟩ :=
    formalPolynomialSquareSubsetAverage_height_bound poisson hMS hH hη w hw hw0
  refine ⟨C, hC, ?_⟩
  intro X hX M hM α hα S
  have hX0 : 0 ≤ X := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : 0 < ⌊M⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((Nat.one_le_floor_iff M).mpr (by linarith))
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
  have hpow : (X * (⌊M⌋₊ : ℝ)) ^ η ≤ (X * M) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM hX0) hη.le
  have hshape := PolynomialHeight.second_shape_mono hX0 (Nat.cast_nonneg ⌊M⌋₊) hNM
  exact (hsubset X hX ⌊M⌋₊ hN α hα S).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hshape (by positivity) (by positivity))

#print axioms formalWeightedPolynomial_square_real_lattice_summable
#print axioms formalPolynomialSquareAverage_eq_ofReal_tsum
#print axioms formalPolynomialSquareAverage_norm_eq_real_tsum
#print axioms formalPolynomialSquareSubsetAverage_le_full
#print axioms formalPolynomialSquareSubsetAverage_height_bound
#print axioms formalPolynomialSquareSubsetAverage_real_height_bound

end EllipticFirstMoment
