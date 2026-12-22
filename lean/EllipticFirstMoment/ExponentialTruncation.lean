import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit exponential truncation for polynomially bounded coefficients.
The decay rate may vary provided it is at least `2*a`. Both summability and
the error after the actual finite range are conclusions. No elliptic moment
or tail bound is assumed. The application to actual coefficients and the
paper's height-dependent cutoff remains separate. Development draft. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem polynomial_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (k : ℕ) :
    x ^ k * Real.exp (-a * x) ≤ (k.factorial : ℝ) / a ^ k := by
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h := (div_le_iff₀ hk).mp
    (Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) k)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-a * x)).le
  have he : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
    rw [← Real.exp_add]
    simp
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  calc
    (x ^ k * Real.exp (-a * x)) * a ^ k =
        (a * x) ^ k * Real.exp (-a * x) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (a * x) * (k.factorial : ℝ)) * Real.exp (-a * x) := h'
    _ = _ := by rw [mul_assoc, mul_comm (k.factorial : ℝ), ← mul_assoc, he, one_mul]

theorem exponential_geometric_mass_le {a : ℝ} (ha : 0 < a) :
    (1 - Real.exp (-a))⁻¹ ≤ 1 + a⁻¹ := by
  have he : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hid : (1 - Real.exp (-a))⁻¹ = Real.exp a / (Real.exp a - 1) := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero, ne_of_gt (sub_pos.mpr he)] <;> ring
  have hid' : 1 + a⁻¹ = (a + 1) / a := by
    field_simp [ha.ne']
  rw [hid, hid']
  apply (div_le_div_iff₀ (sub_pos.mpr he) ha).mpr
  nlinarith [Real.add_one_le_exp a]

theorem exponential_coefficient_geometric_majorant
    (c : ℕ → ℂ) {C a α : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hα : 2 * a ≤ α) (k : ℕ) (hc : ∀ n, ‖c n‖ ≤ C * (n : ℝ) ^ k)
    (n : ℕ) :
    ‖c n * (Real.exp (-α * (n : ℝ)) : ℂ)‖ ≤
      (C * ((k.factorial : ℝ) / a ^ k)) * (Real.exp (-a)) ^ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(2 * a) * (n : ℝ)) =
      Real.exp (-a * (n : ℝ)) * Real.exp (-a * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (C * (n : ℝ) ^ k) * Real.exp (-(2 * a) * (n : ℝ)) := by
      apply mul_le_mul (hc n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
      exact mul_le_mul_of_nonneg_right (neg_le_neg hα) (Nat.cast_nonneg n)
    _ = C * ((n : ℝ) ^ k * Real.exp (-a * (n : ℝ))) *
        Real.exp (-a * (n : ℝ)) := by rw [he]; ring
    _ ≤ (C * ((k.factorial : ℝ) / a ^ k)) * Real.exp (-a * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (polynomial_mul_exp_neg_le ha (Nat.cast_nonneg n) k) hC)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_comm (-a), Real.exp_nat_mul]

/-- A single common lower decay rate gives a common explicit truncation
error. The coefficient bound is pointwise, so it can later be supplied by
the actual local Euler coefficient theorem. -/
theorem exponential_truncation_bound (c : ℕ → ℂ) {C a α : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hα : 2 * a ≤ α) (k M : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * (n : ℝ) ^ k) :
    Summable (fun n : ℕ => c n * (Real.exp (-α * (n : ℝ)) : ℂ)) ∧
    ‖(∑' n : ℕ, c n * (Real.exp (-α * (n : ℝ)) : ℂ)) -
      ∑ n ∈ Finset.range M, c n * (Real.exp (-α * (n : ℝ)) : ℂ)‖ ≤
      (C * ((k.factorial : ℝ) / a ^ k)) *
        Real.exp (-a * (M : ℝ)) * (1 + a⁻¹) := by
  let f : ℕ → ℂ := fun n => c n * (Real.exp (-α * (n : ℝ)) : ℂ)
  let B : ℝ := C * ((k.factorial : ℝ) / a ^ k)
  let r : ℝ := Real.exp (-a)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hB : 0 ≤ B := mul_nonneg hC (div_nonneg (Nat.cast_nonneg _) (pow_pos ha k).le)
  have hmajor (n : ℕ) : ‖f n‖ ≤ B * r ^ n :=
    exponential_coefficient_geometric_majorant c hC ha hα k hc n
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  have hnorm : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor (hgeom.mul_left B)
  have hf : Summable f := hnorm.of_norm
  refine ⟨hf, ?_⟩
  have hnormTail : Summable (fun n => ‖f (n + M)‖) :=
    (summable_nat_add_iff M).mpr hnorm
  have hmajorTail (n : ℕ) : ‖f (n + M)‖ ≤ (B * r ^ M) * r ^ n := by
    calc
      _ ≤ B * r ^ (n + M) := hmajor (n + M)
      _ = _ := by rw [pow_add]; ring
  have htail : ‖∑' n : ℕ, f (n + M)‖ ≤ B * r ^ M * (1 + a⁻¹) := by
    calc
      _ ≤ ∑' n : ℕ, ‖f (n + M)‖ := norm_tsum_le_tsum_norm hnormTail
      _ ≤ ∑' n : ℕ, (B * r ^ M) * r ^ n :=
        hnormTail.tsum_le_tsum hmajorTail (hgeom.mul_left (B * r ^ M))
      _ = B * r ^ M * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_geometric_mass_le ha)
        (mul_nonneg hB (pow_nonneg hr₀ M))
  have hsplit : (∑' n : ℕ, f n) - ∑ n ∈ Finset.range M, f n =
      ∑' n : ℕ, f (n + M) := by
    rw [← hf.sum_add_tsum_nat_add M]
    abel
  change ‖(∑' n : ℕ, f n) - ∑ n ∈ Finset.range M, f n‖ ≤ _
  rw [hsplit]
  have hpow : r ^ M = Real.exp (-a * (M : ℝ)) := by
    rw [mul_comm (-a), Real.exp_nat_mul]
  simpa only [hpow, B] using htail

#print axioms polynomial_mul_exp_neg_le
#print axioms exponential_geometric_mass_le
#print axioms exponential_coefficient_geometric_majorant
#print axioms exponential_truncation_bound

end EllipticFirstMoment
