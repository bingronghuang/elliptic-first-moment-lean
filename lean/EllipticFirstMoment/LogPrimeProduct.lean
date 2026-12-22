import EllipticFirstMoment.CovariancePrimeProductGrowth
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

set_option autoImplicit false

/-! The logarithmic covariance Euler product. The only additional
classical input is the ordinary upper Mertens product bound. The factor
1 + 1/p + 256/p^2 and its reduction to that input are proved here.
See LOG_MERTENS_INPUT_SOURCE_ZH.md for the precise input boundary. -/

namespace EllipticFirstMoment

open scoped BigOperators

/-- A standard upper-bound consequence of Mertens' product theorem.
This is an explicit proposition parameter, not a declared axiom. -/
def ClassicalMertensProductInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (∏ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤ C * Real.log x

theorem mertens_prime_factor_one_le {p : ℕ} (hp : p.Prime) :
    1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

theorem covariance_prime_factor_le_mertens_exp {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2 ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * Real.exp (256 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hG := mertens_prime_factor_one_le hp
  have hG0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := le_trans zero_le_one hG
  have hgeom : 1 + 1 / (p : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr
    have hinv : (1 / (p : ℝ)) * (p : ℝ) = 1 := by field_simp
    have hi : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  have herr : 256 / (p : ℝ) ^ 2 ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (256 / (p : ℝ) ^ 2) := by
    have h := mul_nonneg (sub_nonneg.mpr hG)
      (show 0 ≤ 256 / (p : ℝ) ^ 2 by positivity)
    nlinarith
  calc
    _ ≤ (p : ℝ) / ((p : ℝ) - 1) +
        ((p : ℝ) / ((p : ℝ) - 1)) * (256 / (p : ℝ) ^ 2) :=
      add_le_add hgeom herr
    _ = ((p : ℝ) / ((p : ℝ) - 1)) * (256 / (p : ℝ) ^ 2 + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hG0

/-- The constant precedes the real cutoff and its arbitrary finite
prime subset. The coefficient of 1/p is retained, so the loss is log M,
not a small power or a higher power of log M. -/
theorem covariance_prime_product_logarithmic (hMertens : ClassicalMertensProductInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 2 ≤ M → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, (p : ℝ) ≤ M) →
        (∏ p ∈ S, (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2)) ≤
          C * Real.log M := by
  classical
  obtain ⟨CM, hCM, hproduct⟩ := hMertens
  let Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
  refine ⟨CM * Real.exp (256 * Z), mul_pos hCM (Real.exp_pos _), ?_⟩
  intro M hM S hp hpM
  have hsub : S ⊆ Nat.primesLE ⌊M⌋₊ := by
    intro p hmem
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (by linarith : 0 ≤ M)).mpr (hpM p hmem), hp p hmem⟩
  have hsubset :
      (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) ≤ CM * Real.log M := by
    apply le_trans ?_ (hproduct M hM)
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    · intro p hpS
      exact le_trans zero_le_one (mertens_prime_factor_one_le (hp p hpS))
    · intro p hpP hpS
      exact mertens_prime_factor_one_le (Nat.mem_primesLE.mp hpP).2
  have hsquare : (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ Z :=
    hs.sum_le_tsum S (fun p _ => by positivity)
  have herror : (∏ p ∈ S, Real.exp (256 / (p : ℝ) ^ 2)) ≤
      Real.exp (256 * Z) := by
    calc
      _ = Real.exp (256 * ∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpS
        ring
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsquare (by norm_num))
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∏ p ∈ S, (((p : ℝ) / ((p : ℝ) - 1)) *
        Real.exp (256 / (p : ℝ) ^ 2)) :=
      Finset.prod_le_prod₀ (fun p hpS => by positivity)
        (fun p hpS => covariance_prime_factor_le_mertens_exp (hp p hpS))
    _ = (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) *
        ∏ p ∈ S, Real.exp (256 / (p : ℝ) ^ 2) := Finset.prod_mul_distrib
    _ ≤ (CM * Real.log M) * Real.exp (256 * Z) :=
      mul_le_mul hsubset herror
        (Finset.prod_nonneg (fun p hpS => (Real.exp_pos _).le))
        (mul_nonneg hCM.le hlog)
    _ = _ := by ring

#print axioms mertens_prime_factor_one_le
#print axioms covariance_prime_factor_le_mertens_exp
#print axioms covariance_prime_product_logarithmic

end EllipticFirstMoment
