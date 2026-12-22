import EllipticFirstMoment.CovarianceNormalizedLocal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! Uniform summation of the high-degree local covariance terms.
The numerical majorant is explicit and independent of the prime, the
finite truncation, and the bounded local weight. Draft awaiting build. -/

namespace EllipticFirstMoment

theorem covariance_geometric_hasSum :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) 4 := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h₂ := hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  convert h₁.add h₂ using 1 <;> norm_num <;> ring

theorem covariance_geometric_sum_le (S : Finset ℕ) :
    (∑ n ∈ S, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) ≤ 4 := by
  have h := covariance_geometric_hasSum.summable.sum_le_tsum S
    (fun n _ => by positivity : ∀ n ∉ S, 0 ≤ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
  simpa only [covariance_geometric_hasSum.tsum_eq] using h

theorem covariance_pair_geometric_sum_le (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
      (1 / 2 : ℝ) ^ (i.1 + i.2)) ≤ 16 := by
  classical
  let f (n : ℕ) : ℝ := ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hsub : S ⊆ (S.image Prod.fst).product (S.image Prod.snd) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have he (i : ℕ × ℕ) : ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
      (1 / 2 : ℝ) ^ (i.1 + i.2) = f i.1 * f i.2 := by
    dsimp [f]
    rw [pow_add]
    ring
  simp_rw [he]
  calc
    _ ≤ ∑ i ∈ (S.image Prod.fst).product (S.image Prod.snd), f i.1 * f i.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => mul_nonneg (hf _) (hf _))
    _ = (∑ m ∈ S.image Prod.fst, f m) * ∑ n ∈ S.image Prod.snd, f n := by
      simp only [Finset.product_eq_sprod]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
    _ ≤ 4 * 4 := mul_le_mul (covariance_geometric_sum_le _)
      (covariance_geometric_sum_le _) (Finset.sum_nonneg (fun n _ => hf n)) (by norm_num)
    _ = 16 := by norm_num

/-- Any finite set of exponent pairs of total degree at least k has a
uniform k-th order bound. The majorant sums all pairs, not just a rectangle
whose dimensions could enter the constant. -/
theorem covariance_degree_tail_le {x : ℝ} (hx : 0 ≤ x) (hx₂ : x ≤ 1 / 2)
    (k : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ i ∈ S, k ≤ i.1 + i.2) :
    (∑ i ∈ S, ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) * x ^ (i.1 + i.2)) ≤
      (16 * (2 : ℝ) ^ k) * x ^ k := by
  have hpoint (i : ℕ × ℕ) (hi : i ∈ S) : x ^ (i.1 + i.2) ≤
      ((2 : ℝ) ^ k * x ^ k) * (1 / 2 : ℝ) ^ (i.1 + i.2) := by
    have hk := hS i hi
    have hd : i.1 + i.2 = k + (i.1 + i.2 - k) := by omega
    calc
      _ = x ^ k * x ^ (i.1 + i.2 - k) := by rw [← pow_add, ← hd]
      _ ≤ x ^ k * (1 / 2 : ℝ) ^ (i.1 + i.2 - k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx₂ _) (pow_nonneg hx k)
      _ = _ := by
        have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
              (x ^ k * (1 / 2 : ℝ) ^ (i.1 + i.2 - k)) := by rw [hcancel, one_mul]
          _ = ((2 : ℝ) ^ k * x ^ k) *
              ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (i.1 + i.2 - k)) := by ring
          _ = _ := by rw [← pow_add, ← hd]
  calc
    _ ≤ ∑ i ∈ S, ((2 : ℝ) ^ k * x ^ k) *
        (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ (i.1 + i.2)) := by
      apply Finset.sum_le_sum
      intro i hi
      convert mul_le_mul_of_nonneg_left (hpoint i hi)
        (by positivity : (0 : ℝ) ≤ ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) using 1 <;> ring
    _ = ((2 : ℝ) ^ k * x ^ k) * ∑ i ∈ S,
        ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ (i.1 + i.2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ k * x ^ k) * 16 :=
      mul_le_mul_of_nonneg_left (covariance_pair_geometric_sum_le S) (by positivity)
    _ = _ := by ring

/-- Degree at least four contributes at most 256/p^2 to each actual local
Euler factor, including arbitrary bounded discriminant/good-reduction weights. -/
theorem covariance_local_degree_four_bound (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (w : ZMod p → ZMod p → ℤ) (hw : ∀ a b, |(w a b : ℝ)| ≤ 1)
    (S : Finset (ℕ × ℕ)) (hS : ∀ i ∈ S, 4 ≤ i.1 + i.2) :
    (∑ i ∈ S, |covarianceLocalAverage p w i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)) ≤ 256 / (p : ℝ) ^ 2 := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp₀
  have hs₂ : 2 ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le
    (by norm_num; exact_mod_cast (show 4 ≤ p by omega))
  have hx₂ : 1 / Real.sqrt (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hs₂
  have he : (1 / Real.sqrt (p : ℝ)) ^ 4 = 1 / (p : ℝ) ^ 2 := by
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by omega, pow_mul,
      Real.sq_sqrt hp₀.le]
  calc
    _ ≤ ∑ i ∈ S, ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
        (1 / Real.sqrt (p : ℝ)) ^ (i.1 + i.2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [div_pow, one_pow, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right
        (covarianceLocalAverage_abs_le hH hp w hw i.1 i.2) (pow_nonneg hs.le _)
    _ ≤ (16 * (2 : ℝ) ^ 4) * (1 / Real.sqrt (p : ℝ)) ^ 4 :=
      covariance_degree_tail_le (by positivity) hx₂ 4 S hS
    _ = _ := by rw [he]; norm_num; ring

#print axioms covariance_geometric_hasSum
#print axioms covariance_geometric_sum_le
#print axioms covariance_pair_geometric_sum_le
#print axioms covariance_degree_tail_le
#print axioms covariance_local_degree_four_bound

end EllipticFirstMoment
