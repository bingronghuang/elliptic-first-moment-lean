import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

/-!
# Local recurrences and finite-field cubic traces

The recurrence is the coefficient recurrence of
`(1 - trace * T + good * T^2)⁻¹`. Its algebraic lemmas do not assert
that a chosen trace or good-reduction indicator is attached to a global
elliptic curve. The finite-field trace below is the actual cubic character
sum appearing in `raw:local-trace`, before division by `sqrt p`.
-/

namespace EllipticFirstMoment

section Recurrence

variable {R : Type*} [CommRing R]

/-- Coefficients of the second-order local Euler recurrence. -/
def localCoeff (trace good : R) : ℕ → R
  | 0 => 1
  | 1 => trace
  | n + 2 => trace * localCoeff trace good (n + 1) - good * localCoeff trace good n

@[simp] theorem localCoeff_zero (trace good : R) : localCoeff trace good 0 = 1 := rfl

@[simp] theorem localCoeff_one (trace good : R) : localCoeff trace good 1 = trace := rfl

theorem localCoeff_add_two (trace good : R) (n : ℕ) :
    localCoeff trace good (n + 2) =
      trace * localCoeff trace good (n + 1) - good * localCoeff trace good n := rfl

/-- Equality of the two local inputs propagates to every prime-power coefficient. -/
theorem localCoeff_congr {trace₁ trace₂ good₁ good₂ : R}
    (ht : trace₁ = trace₂) (hg : good₁ = good₂) (n : ℕ) :
    localCoeff trace₁ good₁ n = localCoeff trace₂ good₂ n := by
  subst trace₂
  subst good₂
  rfl

/-- The exact homogeneous scaling law for the local recurrence. -/
theorem localCoeff_scale (u trace good : R) (n : ℕ) :
    localCoeff (u * trace) (u ^ 2 * good) n = u ^ n * localCoeff trace good n := by
  have h : ∀ k, (localCoeff (u * trace) (u ^ 2 * good) k =
      u ^ k * localCoeff trace good k) ∧
      (localCoeff (u * trace) (u ^ 2 * good) (k + 1) =
      u ^ (k + 1) * localCoeff trace good (k + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · exact ih.2
      · rw [show k + 1 + 1 = k + 2 by omega, localCoeff_add_two,
          localCoeff_add_two, ih.1, ih.2]
        simp only [pow_succ]
        ring
  exact (h n).1

/-- A unit-sign twist preserves the good-reduction input. -/
theorem localCoeff_twist {u : R} (hu : u ^ 2 = 1) (trace good : R) (n : ℕ) :
    localCoeff (u * trace) good n = u ^ n * localCoeff trace good n := by
  simpa [hu] using localCoeff_scale u trace good n

theorem localCoeff_neg_trace (trace good : R) (n : ℕ) :
    localCoeff (-trace) good n = (-1) ^ n * localCoeff trace good n := by
  simpa using localCoeff_twist (u := (-1 : R)) (by ring) trace good n

/-- The cusp input is `(trace,good)=(0,0)`, not merely `trace=0`. -/
@[simp] theorem localCoeff_cusp (n : ℕ) : localCoeff (0 : R) 0 (n + 1) = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [localCoeff]

/-- Any common period of trace and good reduction is a period for every coefficient. -/
theorem localCoeff_periodic {trace good : ℤ → R} {period : ℤ}
    (ht : Function.Periodic trace period) (hg : Function.Periodic good period) (n : ℕ) :
    Function.Periodic (fun a => localCoeff (trace a) (good a) n) period := by
  intro a
  exact localCoeff_congr (ht a) (hg a) n

end Recurrence

section CubicTrace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The unnormalized finite-field trace in the short Weierstrass character sum. -/
def cubicTrace (a b : F) : ℤ :=
  - ∑ x : F, quadraticChar F (x ^ 3 + a * x + b)

/-- For each fixed `a`, the complete sum of the trace over `b` vanishes.
This holds for every finite field of odd characteristic. -/
theorem sum_cubicTrace_right (hF : ringChar F ≠ 2) (a : F) :
    ∑ b : F, cubicTrace a b = 0 := by
  simp only [cubicTrace, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have h (x : F) : ∑ b : F, quadraticChar F (x ^ 3 + a * x + b) = 0 := by
    calc
      _ = ∑ b : F, quadraticChar F b :=
        Equiv.sum_comp (Equiv.addLeft (x ^ 3 + a * x)) (quadraticChar F)
      _ = 0 := quadraticChar_sum_zero hF
  simp only [h, Finset.sum_const_zero, neg_zero]

/-- Consequently the complete two-parameter trace average is zero. -/
theorem sum_cubicTrace (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, cubicTrace a b = 0 := by
  simp only [sum_cubicTrace_right hF, Finset.sum_const_zero]

/-- Substitution `x = u*y` proves the actual finite-field quadratic twist law. -/
theorem cubicTrace_twist (a b : F) {u : F} (hu : u ≠ 0) :
    cubicTrace (u ^ 2 * a) (u ^ 3 * b) = quadraticChar F u * cubicTrace a b := by
  have hsum := Equiv.sum_comp (Equiv.mulLeft₀ u hu)
    (fun x : F => quadraticChar F (x ^ 3 + (u ^ 2 * a) * x + u ^ 3 * b))
  have hcube : quadraticChar F (u ^ 3) = quadraticChar F u := by
    rw [map_pow, pow_succ, quadraticChar_sq_one hu, one_mul]
  unfold cubicTrace
  rw [← hsum]
  have heq (x : F) : (u * x) ^ 3 + (u ^ 2 * a) * (u * x) + u ^ 3 * b =
      u ^ 3 * (x ^ 3 + a * x + b) := by ring
  simp only [Equiv.mulLeft₀_apply, heq, map_mul, hcube]
  rw [← Finset.mul_sum, mul_neg]

/-- The nonsingularity indicator of the short cubic, with integer values. -/
def cubicGood (a b : F) : ℤ := if 4 * a ^ 3 + 27 * b ^ 2 = 0 then 0 else 1

omit [Fintype F] in
theorem cubicGood_twist (a b : F) {u : F} (hu : u ≠ 0) :
    cubicGood (u ^ 2 * a) (u ^ 3 * b) = cubicGood a b := by
  have h : 4 * (u ^ 2 * a) ^ 3 + 27 * (u ^ 3 * b) ^ 2 =
      u ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  simp [cubicGood, h, hu]

/-- The unnormalized local coefficients defined by the finite-field cubic system.
The relationship with a global minimal model is a separate theorem, not assumed here. -/
def cubicLocalCoeff (a b : F) (n : ℕ) : ℤ :=
  localCoeff (cubicTrace a b) (Fintype.card F * cubicGood a b) n

theorem cubicLocalCoeff_twist (a b : F) {u : F} (hu : u ≠ 0) (n : ℕ) :
    cubicLocalCoeff (u ^ 2 * a) (u ^ 3 * b) n =
      quadraticChar F u ^ n * cubicLocalCoeff a b n := by
  unfold cubicLocalCoeff
  rw [cubicTrace_twist a b hu, cubicGood_twist a b hu]
  exact localCoeff_twist (quadraticChar_sq_one hu) _ _ n

omit [DecidableEq F] in
/-- Reindexing a two-parameter sum by a nonzero short-equation twist. -/
theorem sum_twist_reindex (f : F → F → ℤ) {u : F} (hu : u ≠ 0) :
    (∑ a : F, ∑ b : F, f (u ^ 2 * a) (u ^ 3 * b)) =
      ∑ a : F, ∑ b : F, f a b := by
  calc
    _ = ∑ a : F, ∑ b : F, f (u ^ 2 * a) b := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [Equiv.mulLeft₀_apply] using
        (Equiv.sum_comp (Equiv.mulLeft₀ (u ^ 3) (pow_ne_zero _ hu))
          (fun b => f (u ^ 2 * a) b))
    _ = _ := by
      simpa only [Equiv.mulLeft₀_apply] using
        (Equiv.sum_comp (Equiv.mulLeft₀ (u ^ 2) (pow_ne_zero _ hu))
          (fun a => ∑ b : F, f a b))

/-- Every odd prime-power index has zero complete local average.
This is a universal identity for the concrete cubic character-sum system. -/
theorem sum_cubicLocalCoeff_odd (hF : ringChar F ≠ 2) {n : ℕ} (hn : Odd n) :
    ∑ a : F, ∑ b : F, cubicLocalCoeff a b n = 0 := by
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := F) hF
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hsum := sum_twist_reindex (fun a b => cubicLocalCoeff a b n) hu0
  simp only [cubicLocalCoeff_twist _ _ hu0, hu, hn.neg_one_pow,
    neg_one_mul, Finset.sum_neg_distrib] at hsum
  omega

/-- The singular cubic `y²=x³` has zero trace in every odd finite field. -/
theorem cubicTrace_cusp (hF : ringChar F ≠ 2) : cubicTrace (0 : F) 0 = 0 := by
  have h (x : F) : quadraticChar F (x ^ 3) = quadraticChar F x := by
    rw [map_pow]
    rcases quadraticChar_isQuadratic F x with hx | hx | hx <;> simp [hx]
  simp only [cubicTrace, zero_mul, add_zero, h, quadraticChar_sum_zero hF, neg_zero]

/-- Therefore its formal local Euler factor is one: every positive coefficient is zero. -/
theorem cubicLocalCoeff_cusp (hF : ringChar F ≠ 2) (n : ℕ) :
    cubicLocalCoeff (0 : F) 0 (n + 1) = 0 := by
  simp [cubicLocalCoeff, cubicTrace_cusp hF, cubicGood]

end CubicTrace

end EllipticFirstMoment
