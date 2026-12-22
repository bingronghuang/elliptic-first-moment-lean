import EllipticFirstMoment.SmallPrimeCoefficientBound
import EllipticFirstMoment.CovarianceLocalTail

set_option autoImplicit false

/-! Uniform finite exponent sums at 2 and 3 for the actual periodic
Euler coefficients. Their finite-field trace bounds were proved by
complete enumeration. No small-prime estimate is assumed here.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

theorem smallPrime_geometric_hasSum :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n) 16 := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)
  have h₂ := hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  convert h₁.add h₂ using 1 <;> norm_num <;> ring

theorem smallPrime_geometric_sum_le (S : Finset ℕ) :
    (∑ n ∈ S, ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n) ≤ 16 := by
  have h := smallPrime_geometric_hasSum.summable.sum_le_tsum S
    (fun n _ => by positivity : ∀ n ∉ S, 0 ≤ ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n)
  simpa only [smallPrime_geometric_hasSum.tsum_eq] using h

theorem smallPrime_pair_geometric_sum_le (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
      (3 / 4 : ℝ) ^ (i.1 + i.2)) ≤ 256 := by
  classical
  let f (n : ℕ) : ℝ := ((n : ℝ) + 1) * (3 / 4 : ℝ) ^ n
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hsub : S ⊆ (S.image Prod.fst).product (S.image Prod.snd) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have he (i : ℕ × ℕ) : ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
      (3 / 4 : ℝ) ^ (i.1 + i.2) = f i.1 * f i.2 := by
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
    _ ≤ 16 * 16 := mul_le_mul (smallPrime_geometric_sum_le _)
      (smallPrime_geometric_sum_le _) (Finset.sum_nonneg (fun n _ => hf n)) (by norm_num)
    _ = 256 := by norm_num

namespace SmallPrime

/-- A fixed bound, uniform in the model and in both exponent cutoffs. -/
theorem extended_pair_central_mass_le {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (a b : ℤ) (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S,
      |((extendedLocalCoefficient p a b i.1 : ℝ) / (Real.sqrt p) ^ i.1) *
        ((extendedLocalCoefficient p a b i.2 : ℝ) / (Real.sqrt p) ^ i.2)| /
          (Real.sqrt p) ^ (i.1 + i.2)) ≤ 256 := by
  have hp₂ : (2 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs₄ : 4 / 3 ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hi : 1 / Real.sqrt (p : ℝ) ≤ 3 / 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hs₄
    norm_num at h
    simpa only [one_div] using h
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans (smallPrime_pair_geometric_sum_le S)
  rw [abs_mul]
  have hcoeff := mul_le_mul
    (extendedLocalCoefficient_normalized_abs_le_succ hp a b i.1)
    (extendedLocalCoefficient_normalized_abs_le_succ hp a b i.2)
    (abs_nonneg _) (by positivity)
  calc
    _ ≤ (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) / (Real.sqrt p) ^ (i.1 + i.2) :=
      div_le_div_of_nonneg_right hcoeff (pow_nonneg hs.le _)
    _ = (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) *
        (1 / Real.sqrt (p : ℝ)) ^ (i.1 + i.2) := by
      rw [div_pow, one_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hi _) (by positivity)

/-- Averaging over the actual period p^7 cannot increase this bound.
Weights of absolute value at most one may depend on the model. -/
theorem extended_pair_period_average_mass_le {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (S : Finset (ℕ × ℕ))
    (w : ZMod (p ^ 7) → ZMod (p ^ 7) → ℝ) (hw : ∀ a b, |w a b| ≤ 1) :
    (∑ a : ZMod (p ^ 7), ∑ b : ZMod (p ^ 7),
      |w a b| * (∑ i ∈ S,
        |((extendedLocalCoefficient p a.val b.val i.1 : ℝ) / (Real.sqrt p) ^ i.1) *
          ((extendedLocalCoefficient p a.val b.val i.2 : ℝ) / (Real.sqrt p) ^ i.2)| /
            (Real.sqrt p) ^ (i.1 + i.2))) / (p : ℝ) ^ 14 ≤ 256 := by
  have hp0 : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  apply (div_le_iff₀ (pow_pos hp0 14)).mpr
  calc
    _ ≤ ∑ _a : ZMod (p ^ 7), ∑ _b : ZMod (p ^ 7), (256 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hmass := extended_pair_central_mass_le hp (a.val : ℤ) (b.val : ℤ) S
      have hnonneg : 0 ≤ (∑ i ∈ S,
          |((extendedLocalCoefficient p a.val b.val i.1 : ℝ) / (Real.sqrt p) ^ i.1) *
            ((extendedLocalCoefficient p a.val b.val i.2 : ℝ) / (Real.sqrt p) ^ i.2)| /
              (Real.sqrt p) ^ (i.1 + i.2)) :=
        Finset.sum_nonneg (fun i hi => by positivity)
      exact (mul_le_mul_of_nonneg_right (hw a b) hnonneg).trans
        (by simpa only [one_mul] using hmass)
    _ = _ := by simp [ZMod.card]; ring

end SmallPrime

#print axioms smallPrime_geometric_hasSum
#print axioms smallPrime_geometric_sum_le
#print axioms smallPrime_pair_geometric_sum_le
#print axioms SmallPrime.extended_pair_central_mass_le
#print axioms SmallPrime.extended_pair_period_average_mass_le

end EllipticFirstMoment
