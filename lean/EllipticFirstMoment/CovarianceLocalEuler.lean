import EllipticFirstMoment.CovarianceLocalTail

set_option autoImplicit false

/-! The complete unweighted local Euler factor in cov:complete-main.
Odd total degrees and the (2,0),(0,2) allocations vanish. The surviving
(1,1) allocation and the proved high-degree tail give an explicit bound
for every finite truncation. Draft awaiting compilation. -/

namespace EllipticFirstMoment

private theorem covariance_prime_conditions {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ringChar (ZMod p) ≠ 2 ∧ (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  refine ⟨by rw [ZMod.ringChar_zmod_n]; omega, ?_, ?_⟩
  · intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  · intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
    omega

/-- The central weights p^(-(m+n)/2) are included here, in addition to
the analytic normalization of each local coefficient. -/
theorem covariance_local_low_degree_le {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (i : ℕ × ℕ) (hi : i.1 + i.2 < 4) :
    |covarianceLocalAverage p (fun _ _ => 1) i.1 i.2| /
        (Real.sqrt p) ^ (i.1 + i.2) ≤
      (if i = (0, 0) then (1 : ℝ) else 0) +
        (if i = (1, 1) then 1 / (p : ℝ) else 0) := by
  obtain ⟨hF, h2, h3⟩ := covariance_prime_conditions hp
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rcases i with ⟨m, n⟩
  dsimp only at hi ⊢
  by_cases hodd : Odd (m + n)
  · rw [covarianceLocalAverage_odd (by omega) (fun _ _ => 1)
      (fun _ _ _ _ => rfl) hodd, abs_zero, zero_div]
    positivity
  have heven := Nat.not_odd_iff_even.mp hodd
  obtain ⟨j, hj⟩ := heven
  have hdegree : m + n = 0 ∨ m + n = 2 := by omega
  rcases hdegree with hzero | htwo
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst m
    subst n
    simp [covarianceLocalAverage_zero_zero]
  · have hcases : (m = 2 ∧ n = 0) ∨ (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [covarianceLocalAverage_two_zero hF h2 h3]
      simp
    · rw [covarianceLocalAverage_zero_two hF h2 h3]
      simp
    · have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have hdiv : 1 / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr hp1
      rw [covarianceLocalAverage_one_one hF, abs_of_nonneg (by linarith),
        show 1 + 1 = (2 : ℕ) by omega, Real.sq_sqrt hpR.le]
      simp only [Prod.mk.injEq, Nat.one_ne_zero, false_and, if_false, if_true,
        zero_add]
      exact div_le_div_of_nonneg_right (by linarith [one_div_nonneg.mpr hpR.le]) hpR.le

/-- Each unrestricted local factor is 1+O(1/p), with a uniform O(1/p^2)
remainder after degree two. The finite exponent set is arbitrary. -/
theorem covariance_local_euler_factor_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, |covarianceLocalAverage p (fun _ _ => 1) i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)) ≤ 1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2 := by
  classical
  let f (i : ℕ × ℕ) : ℝ := |covarianceLocalAverage p (fun _ _ => 1) i.1 i.2| /
    (Real.sqrt p) ^ (i.1 + i.2)
  have hp₀ : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpoint (i : ℕ × ℕ) : f i ≤
      (if i = (0, 0) then (1 : ℝ) else 0) +
        (if i = (1, 1) then 1 / (p : ℝ) else 0) +
          (if 4 ≤ i.1 + i.2 then f i else 0) := by
    by_cases hi : 4 ≤ i.1 + i.2
    · rw [if_pos hi]
      have hnonneg : (0 : ℝ) ≤ (if i = (0, 0) then 1 else 0) +
          (if i = (1, 1) then 1 / (p : ℝ) else 0) := by positivity
      linarith
    · rw [if_neg hi, add_zero]
      exact covariance_local_low_degree_le hp i (by omega)
  have hfirst : (∑ i ∈ S, if i = (0, 0) then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hmem : (0, 0) ∈ S <;> simp [hmem]
  have hsecond : (∑ i ∈ S, if i = (1, 1) then 1 / (p : ℝ) else 0) ≤ 1 / (p : ℝ) := by
    by_cases hmem : (1, 1) ∈ S <;> simp [hmem, one_div_nonneg.mpr hp₀]
  have htail : (∑ i ∈ S, if 4 ≤ i.1 + i.2 then f i else 0) ≤ 256 / (p : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    exact covariance_local_degree_four_bound hH hp (fun _ _ => 1)
      (by intros; norm_num) (S.filter (fun i => 4 ≤ i.1 + i.2))
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  change (∑ i ∈ S, f i) ≤ _
  calc
    _ ≤ ∑ i ∈ S, ((if i = (0, 0) then (1 : ℝ) else 0) +
        (if i = (1, 1) then 1 / (p : ℝ) else 0) +
          (if 4 ≤ i.1 + i.2 then f i else 0)) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (∑ i ∈ S, if i = (0, 0) then (1 : ℝ) else 0) +
        (∑ i ∈ S, if i = (1, 1) then 1 / (p : ℝ) else 0) +
          (∑ i ∈ S, if 4 ≤ i.1 + i.2 then f i else 0) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add hfirst hsecond) htail

#print axioms covariance_local_low_degree_le
#print axioms covariance_local_euler_factor_le

end EllipticFirstMoment
