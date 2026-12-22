import EllipticFirstMoment.PolynomialHeightMoments
import EllipticFirstMoment.PolynomialRealCutoff
import EllipticFirstMoment.SingularCompactRemoval
import Mathlib.Topology.Algebra.GroupWithZero

set_option autoImplicit false

/-!
# The actual nonsingular first polynomial moment

The integer-pair average is identified with the sum over actual short
models by an explicit equivalence. For a compactly supported Schwartz
weight, the existing finite-support deletion identity gives the exact
singular difference. Its bound is applied after the same fixed change of
weight as in PolynomialHeightMoments, so every real X >= 2 is included.

The singular error is absorbed in the original X^(-2/3) N term. Constants
precede X, N and the arbitrary common coefficient sequence. The only
analytic or arithmetic inputs are the named Poisson, mean-square and
Hasse inputs. Both natural cutoffs and sharp real cutoffs are covered;
no primitivity or actual Euler-coefficient identification is asserted.
Awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace PolynomialNonsingular

/-- The actual two integer coefficients determine a short model. -/
def modelEquiv : ShortModel ≃ ℤ × ℤ where
  toFun E := (E.a, E.b)
  invFun n := ⟨n.1, n.2⟩
  left_inv E := by cases E; rfl
  right_inv n := by cases n; rfl

/-- Reindexing by the actual model equivalence needs no convergence input. -/
theorem model_tsum_eq (f : ShortModel → ℂ) :
    (∑' E : ShortModel, f E) = ∑' n : ℤ × ℤ, f ⟨n.1, n.2⟩ :=
  (modelEquiv.symm.tsum_eq f).symm

theorem scaledSchwartzTwo_hasCompactSupport (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) :
    HasCompactSupport (scaledSchwartzTwo w c d hc hd : ℝ × ℝ → ℂ) := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (Homeomorph.mulLeft₀ c hc.ne').prodCongr (Homeomorph.mulLeft₀ d hd.ne')
  have he : (scaledSchwartzTwo w c d hc hd : ℝ × ℝ → ℂ) =
      (w : ℝ × ℝ → ℂ) ∘ e := by
    funext z
    rcases z with ⟨x, y⟩
    rfl
  rw [he]
  exact hw.comp_homeomorph e

theorem canonical_full_average_eq (w : 𝓢(ℝ × ℝ, ℂ)) (X : ℝ)
    (N : ℕ) (α : ℕ → ℂ) :
    (∑' E : ShortModel, scaledModelWeight w X E *
        formalWeightedPolynomial E.a E.b N α) /
      ((X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        formalPolynomialAverage w (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N α := by
  rw [model_tsum_eq]
  simp only [formalPolynomialAverage, scaledModelWeight, Real.sqrt_eq_rpow]

theorem singular_error_absorb {X n η : ℝ}
    (hX : 1 ≤ X) (hn : 1 ≤ n) (hη : 0 ≤ η) :
    X ^ (-(2 / 3 : ℝ)) * n ^ (1 / 2 + η) ≤
      (X * n) ^ η *
        (1 + X ^ (-(2 / 3 : ℝ)) * n + X ^ (-(1 / 3 : ℝ)) * Real.sqrt n +
          X ^ (-(7 / 6 : ℝ)) * n ^ (3 / 2 : ℝ)) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hnX : n ≤ X * n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hnpos.le
  have hsmall : n ^ (1 / 2 : ℝ) ≤ n := by
    calc
      _ ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = n := Real.rpow_one n
  have hpower : n ^ (1 / 2 + η) ≤ (X * n) ^ η * n := by
    calc
      _ = n ^ (1 / 2 : ℝ) * n ^ η := Real.rpow_add hnpos _ _
      _ ≤ n * (X * n) ^ η :=
        mul_le_mul hsmall (Real.rpow_le_rpow hnpos.le hnX hη) (by positivity) hnpos.le
      _ = _ := mul_comm _ _
  have hshape : X ^ (-(2 / 3 : ℝ)) * n ≤
      1 + X ^ (-(2 / 3 : ℝ)) * n + X ^ (-(1 / 3 : ℝ)) * Real.sqrt n +
        X ^ (-(7 / 6 : ℝ)) * n ^ (3 / 2 : ℝ) := by
    have haxis : 0 ≤ X ^ (-(1 / 3 : ℝ)) * Real.sqrt n := by positivity
    have hlast : 0 ≤ X ^ (-(7 / 6 : ℝ)) * n ^ (3 / 2 : ℝ) := by positivity
    linarith
  calc
    _ ≤ X ^ (-(2 / 3 : ℝ)) * ((X * n) ^ η * n) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = (X * n) ^ η * (X ^ (-(2 / 3 : ℝ)) * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hshape (by positivity)

end PolynomialNonsingular

/-- The normalized first moment on all actual nonsingular short models. -/
noncomputable def formalPolynomialNonsingularAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) : ℂ :=
  (∑' E : ShortModel, w ((E.a : ℝ) / A, (E.b : ℝ) / B) *
    (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b N α else 0)) /
      ((A * B : ℝ) : ℂ)

theorem formalPolynomialNonsingularAverage_diagonal_rescale
    (w : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialNonsingularAverage w (A / c) (B / d) N α =
      ((c * d : ℝ) : ℂ) *
        formalPolynomialNonsingularAverage (scaledSchwartzTwo w c d hc hd) A B N α := by
  let F : ℤ × ℤ → ℂ := fun n =>
    if (⟨n.1, n.2⟩ : ShortModel).discriminant ≠ 0 then
      formalWeightedPolynomial n.1 n.2 N α else 0
  have h := PolynomialHeight.model_average_rescale w c d hc hd A B F
  simpa only [formalPolynomialNonsingularAverage, PolynomialNonsingular.model_tsum_eq, F] using h

/-- The full-minus-nonsingular difference is the actual singular sum. -/
theorem formalPolynomialAverage_sub_nonsingular_canonical
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {X : ℝ} (hX : 0 < X) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialAverage w (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N α -
        formalPolynomialNonsingularAverage w (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N α =
      (∑' E : ShortModel, scaledModelWeight w X E *
        (if E.discriminant = 0 then formalWeightedPolynomial E.a E.b N α else 0)) /
          ((X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have h := congrArg
    (fun z : ℂ => z / ((X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    (compact_formalPolynomial_deletion_identity hw hX N α)
  rw [sub_div, PolynomialNonsingular.canonical_full_average_eq] at h
  simpa only [formalPolynomialNonsingularAverage, scaledModelWeight, Real.sqrt_eq_rpow] using h

theorem formalPolynomialAverage_sub_nonsingular_canonical_bound
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N α -
          formalPolynomialNonsingularAverage w (X ^ (1 / 3 : ℝ)) (Real.sqrt X) N α‖ ≤
        C * X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η) := by
  obtain ⟨C, hC, hbound⟩ := compact_singular_formalPolynomial_normalized hH w.continuous hw hη
  refine ⟨C, hC, ?_⟩
  intro X hX N hN α hα
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  rw [formalPolynomialAverage_sub_nonsingular_canonical w hw hXpos N α,
    norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ))]
  simpa only [neg_div] using hbound X hX N hN α (fun n _hn => hα n)

/-- The manuscript's first-moment bound after actual singular deletion.
The fixed compact weight determines the constant before X, N and alpha. -/
theorem formalPolynomialNonsingularAverage_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialNonsingularAverage w
        ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) N α‖ ≤
        C * (X * (N : ℝ)) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * N + X ^ (-(1 / 3 : ℝ)) * Real.sqrt N +
            X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  let c : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := Real.sqrt 27
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  let w' : 𝓢(ℝ × ℝ, ℂ) := scaledSchwartzTwo w c d hc hd
  have hw' : HasCompactSupport (w' : ℝ × ℝ → ℂ) :=
    PolynomialNonsingular.scaledSchwartzTwo_hasCompactSupport w hw c d hc hd
  obtain ⟨C₀, hC₀, hfull⟩ := formalPolynomialAverage_height_bound poisson hMS hH hη w
  obtain ⟨C₁, hC₁, hsingular⟩ :=
    formalPolynomialAverage_sub_nonsingular_canonical_bound hH hη w' hw'
  let D : ℝ := c * d * C₁
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C₀ + D, add_pos hC₀ hD, ?_⟩
  intro X hX N hN α hα
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hN1 : 1 ≤ (N : ℝ) := by
    have hN1' : 1 ≤ N := hN
    exact_mod_cast hN1'
  have hAscale : (X / 4) ^ (1 / 3 : ℝ) = X ^ (1 / 3 : ℝ) / c := by
    dsimp only [c]
    exact Real.div_rpow hXpos.le (by norm_num) _
  have hBscale : Real.sqrt (X / 27) = Real.sqrt X / d := by
    dsimp only [d]
    exact Real.sqrt_div hXpos.le _
  let P : ℂ := formalPolynomialAverage w
    ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) N α
  let Q : ℂ := formalPolynomialNonsingularAverage w
    ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) N α
  let R : ℝ := (X * (N : ℝ)) ^ η
  let T : ℝ := 1 + X ^ (-(2 / 3 : ℝ)) * N +
    X ^ (-(1 / 3 : ℝ)) * Real.sqrt N + X ^ (-(7 / 6 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ)
  have hfull' : ‖P‖ ≤ C₀ * R * T := hfull X hX N hN α hα
  have hdiff : ‖P - Q‖ ≤ D * X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η) := by
    dsimp only [P, Q]
    rw [hAscale, hBscale,
      formalPolynomialAverage_diagonal_rescale w c d hc hd,
      formalPolynomialNonsingularAverage_diagonal_rescale w c d hc hd,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hc hd)]
    calc
      _ ≤ (c * d) * (C₁ * X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η)) :=
        mul_le_mul_of_nonneg_left (hsingular X hX1 N hN α hα) (mul_pos hc hd).le
      _ = _ := by dsimp only [D]; ring
  have habsorb : X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η) ≤ R * T :=
    PolynomialNonsingular.singular_error_absorb hX1 hN1 hη.le
  have hdiff' : ‖P - Q‖ ≤ D * R * T := by
    calc
      _ ≤ D * X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η) := hdiff
      _ = D * (X ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 2 + η)) := by ring
      _ ≤ D * (R * T) := mul_le_mul_of_nonneg_left habsorb hD.le
      _ = _ := by ring
  change ‖Q‖ ≤ (C₀ + D) * R * T
  calc
    _ = ‖P - (P - Q)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖P‖ + ‖P - Q‖ := norm_sub_le _ _
    _ ≤ C₀ * R * T + D * R * T := add_le_add hfull' hdiff'
    _ = _ := by ring

/-- The same nonsingular moment for the exact integer support n <= M.
The floor describes the sharp real cutoff by formalWeightedPolynomial_real_cutoff. -/
theorem formalPolynomialNonsingularAverage_real_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ M : ℝ, 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialNonsingularAverage w
        ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) ⌊M⌋₊ α‖ ≤
        C * (X * M) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * M + X ^ (-(1 / 3 : ℝ)) * Real.sqrt M +
            X ^ (-(7 / 6 : ℝ)) * M ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := formalPolynomialNonsingularAverage_height_bound poisson hMS hH hη w hw
  refine ⟨C, hC, ?_⟩
  intro X hX M hM α hα
  have hX0 : 0 ≤ X := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : 0 < ⌊M⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((Nat.one_le_floor_iff M).mpr (by linarith))
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
  have hpower : (X * (⌊M⌋₊ : ℝ)) ^ η ≤ (X * M) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM hX0) hη.le
  have hshape := PolynomialHeight.first_shape_mono hX0 (Nat.cast_nonneg ⌊M⌋₊) hNM
  exact (hbound X hX ⌊M⌋₊ hN α hα).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpower hC.le) hshape (by positivity) (by positivity))

#print axioms PolynomialNonsingular.modelEquiv
#print axioms PolynomialNonsingular.model_tsum_eq
#print axioms PolynomialNonsingular.scaledSchwartzTwo_hasCompactSupport
#print axioms PolynomialNonsingular.canonical_full_average_eq
#print axioms PolynomialNonsingular.singular_error_absorb
#print axioms formalPolynomialNonsingularAverage
#print axioms formalPolynomialNonsingularAverage_diagonal_rescale
#print axioms formalPolynomialAverage_sub_nonsingular_canonical
#print axioms formalPolynomialAverage_sub_nonsingular_canonical_bound
#print axioms formalPolynomialNonsingularAverage_height_bound
#print axioms formalPolynomialNonsingularAverage_real_height_bound

end EllipticFirstMoment
