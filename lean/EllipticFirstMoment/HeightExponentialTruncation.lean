import EllipticFirstMoment.ExponentialTruncation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform conversion of the explicit exponential tail into arbitrary
negative powers of height. The constant is chosen before the height,
the individual scale and the cutoff. No negligibility estimate is an
input. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

/-- The explicit tail constant at a length bounded polynomially in Y
is negligible once the cutoff is at least that length times Y^ξ. -/
theorem height_exponential_tail_arbitrary_power {B ξ A : ℝ}
    (hB : 0 ≤ B) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ L R : ℝ, 0 < L → L ≤ Y ^ B → L * Y ^ ξ ≤ R →
      (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L) ≤ C * Y ^ (-A) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((A + 2 * B) / ξ)
  have hdegree : A + 2 * B ≤ ξ * (k : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hξ).mp hk
  let D : ℝ := (k.factorial : ℝ) / (1 / 2 : ℝ) ^ k
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨6 * D, by positivity, ?_⟩
  intro Y hY L R hL hLB hR
  have hY₀ : 0 < Y := by linarith
  have hYB : 1 ≤ Y ^ B := Real.one_le_rpow hY hB
  have hYξ : 0 < Y ^ ξ := Real.rpow_pos_of_pos hY₀ ξ
  have hcoefficient : 2 * L * (1 + 2 * L) ≤ 6 * Y ^ (2 * B) := by
    have h₁ : 2 * L ≤ 2 * Y ^ B := by linarith
    have h₂ : 1 + 2 * L ≤ 3 * Y ^ B := by linarith
    have hp : (Y ^ B) ^ (2 : ℕ) = Y ^ (2 * B) := by
      rw [← Real.rpow_mul_natCast hY₀.le]
      congr 1
      norm_num <;> ring
    calc
      _ ≤ (2 * Y ^ B) * (3 * Y ^ B) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = 6 * Y ^ (2 * B) := by rw [← hp]; ring
  have hexp : Real.exp (-R / (2 * L)) ≤ Real.exp (-(Y ^ ξ) / 2) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr
    nlinarith
  have hpolynomial : Y ^ (A + 2 * B) * Real.exp (-(Y ^ ξ) / 2) ≤ D := by
    have hr : Y ^ (A + 2 * B) ≤ (Y ^ ξ) ^ k := by
      rw [← Real.rpow_mul_natCast hY₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hY hdegree
    calc
      _ ≤ (Y ^ ξ) ^ k * Real.exp (-(Y ^ ξ) / 2) :=
        mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
      _ ≤ D := by
        simpa only [show -(1 / 2 : ℝ) * Y ^ ξ = -(Y ^ ξ) / 2 by ring, D] using
          polynomial_mul_exp_neg_le (by norm_num : (0 : ℝ) < 1 / 2) hYξ.le k
  have hproduct : Y ^ (-A) * Y ^ (A + 2 * B) = Y ^ (2 * B) := by
    rw [← Real.rpow_add hY₀]
    congr 1
    ring
  calc
    _ = (2 * L * (1 + 2 * L)) * Real.exp (-R / (2 * L)) := by ring
    _ ≤ (6 * Y ^ (2 * B)) * Real.exp (-(Y ^ ξ) / 2) :=
      mul_le_mul hcoefficient hexp (Real.exp_pos _).le (by positivity)
    _ = (6 * Y ^ (-A)) *
        (Y ^ (A + 2 * B) * Real.exp (-(Y ^ ξ) / 2)) := by rw [← hproduct]; ring
    _ ≤ (6 * Y ^ (-A)) * D :=
      mul_le_mul_of_nonneg_left hpolynomial (by positivity)
    _ = (6 * D) * Y ^ (-A) := by ring

#print axioms height_exponential_tail_arbitrary_power

end EllipticFirstMoment
