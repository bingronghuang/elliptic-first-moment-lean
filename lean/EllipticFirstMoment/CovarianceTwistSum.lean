import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The gcd sum over two covariance twists

The quotient is the manuscript's actual integer `d₁ d₂ / gcd(d₁,d₂)²`.
The map to `(d₁/g, d₂/g, g)` is injective. After this reindexing, the
number of possible common factors is at most `N / max(a,b)`, hence at
most `N / sqrt(a b)`. Two convergent p-series give the uniform linear
bound. No coprimality or squarefreeness restriction is needed for this
enlarged sum. Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def covarianceTwistQuotient (d₁ d₂ : ℕ) : ℕ :=
  d₁ * d₂ / (d₁.gcd d₂) ^ 2

def covarianceGcdParameters (d : ℕ × ℕ) : Σ _ : ℕ × ℕ, ℕ :=
  ⟨(d.1 / d.1.gcd d.2, d.2 / d.1.gcd d.2), d.1.gcd d.2⟩

theorem covarianceTwistQuotient_eq (d₁ d₂ : ℕ) :
    covarianceTwistQuotient d₁ d₂ = (d₁ / d₁.gcd d₂) * (d₂ / d₁.gcd d₂) := by
  unfold covarianceTwistQuotient
  rw [pow_two]
  exact (Nat.div_mul_div_comm (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_right d₁ d₂)).symm

theorem covarianceTwistQuotient_cast (d₁ d₂ : ℕ) :
    (covarianceTwistQuotient d₁ d₂ : ℝ) =
      (d₁ : ℝ) * (d₂ : ℝ) / (d₁.gcd d₂ : ℝ) ^ 2 := by
  have hdiv : (d₁.gcd d₂) ^ 2 ∣ d₁ * d₂ := by
    simpa only [pow_two] using
      mul_dvd_mul (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_right d₁ d₂)
  rw [covarianceTwistQuotient, Nat.cast_div_charZero hdiv, Nat.cast_mul, Nat.cast_pow]

theorem covarianceGcdParameters_reconstruct (d : ℕ × ℕ) :
    ((covarianceGcdParameters d).1.1 * (covarianceGcdParameters d).2,
      (covarianceGcdParameters d).1.2 * (covarianceGcdParameters d).2) = d := by
  apply Prod.ext
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_left d.1 d.2)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right d.1 d.2)

theorem covarianceGcdParameters_injective : Function.Injective covarianceGcdParameters := by
  intro a b hab
  have he := congrArg
    (fun z : Σ _ : ℕ × ℕ, ℕ => (z.1.1 * z.2, z.1.2 * z.2)) hab
  simpa only [covarianceGcdParameters_reconstruct] using he

/-- The actual gcd parameters lie in the enlarged finite sigma set. -/
theorem covarianceGcdParameters_mem {N : ℕ} {d : ℕ × ℕ}
    (hd : d ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N)) :
    covarianceGcdParameters d ∈
      ((Finset.Icc 1 N).product (Finset.Icc 1 N)).sigma
        (fun ab => Finset.Icc 1 (N / max ab.1 ab.2)) := by
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hd
  have h₁ := Finset.mem_Icc.mp hd₁
  have h₂ := Finset.mem_Icc.mp hd₂
  let g := d.1.gcd d.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d.2 h₁.1
  have ha : 0 < d.1 / g :=
    Nat.div_pos (Nat.le_of_dvd h₁.1 (Nat.gcd_dvd_left d.1 d.2)) hg
  have hb : 0 < d.2 / g :=
    Nat.div_pos (Nat.le_of_dvd h₂.1 (Nat.gcd_dvd_right d.1 d.2)) hg
  apply Finset.mem_sigma.mpr
  change (d.1 / g, d.2 / g) ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) ∧
    g ∈ Finset.Icc 1 (N / max (d.1 / g) (d.2 / g))
  refine ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha, (Nat.div_le_self d.1 g).trans h₁.2⟩,
      Finset.mem_Icc.mpr ⟨hb, (Nat.div_le_self d.2 g).trans h₂.2⟩⟩, ?_⟩
  apply Finset.mem_Icc.mpr
  refine ⟨hg, ?_⟩
  apply (Nat.le_div_iff_mul_le (ha.trans_le (le_max_left _ _))).mpr
  rcases le_total (d.1 / g) (d.2 / g) with hab | hba
  · rw [max_eq_right hab, Nat.mul_div_cancel' (Nat.gcd_dvd_right d.1 d.2)]
    exact h₂.2
  · rw [max_eq_left hba, Nat.mul_div_cancel' (Nat.gcd_dvd_left d.1 d.2)]
    exact h₁.2

theorem covariance_twist_sum_le_gcd_box (η : ℝ) (N : ℕ) :
    (∑ d ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
      (covarianceTwistQuotient d.1 d.2 : ℝ) ^ (-1 + η)) ≤
      ∑ ab ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        ((N / max ab.1 ab.2 : ℕ) : ℝ) * ((ab.1 * ab.2 : ℕ) : ℝ) ^ (-1 + η) := by
  let T := ((Finset.Icc 1 N).product (Finset.Icc 1 N)).sigma
    (fun ab => Finset.Icc 1 (N / max ab.1 ab.2))
  have hsub : ((Finset.Icc 1 N).product (Finset.Icc 1 N)).image
      covarianceGcdParameters ⊆ T := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    exact covarianceGcdParameters_mem hd
  calc
    _ ≤ ∑ z ∈ T, ((z.1.1 * z.1.2 : ℕ) : ℝ) ^ (-1 + η) := by
      apply Finset.sum_le_sum_of_injOn covarianceGcdParameters
        (fun a _ b _ hab => covarianceGcdParameters_injective hab) hsub
      · intro d _
        exact le_of_eq (by simp only [covarianceTwistQuotient_eq, covarianceGcdParameters])
      · intro z _ _
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = _ := by
      dsimp only [T]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro ab _
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- The common-factor count is bounded by a separable product weight.
The exponent identity is valid for every real `η`. -/
theorem covariance_gcd_box_term_le (N : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (η : ℝ) :
    ((N / max a b : ℕ) : ℝ) * ((a * b : ℕ) : ℝ) ^ (-1 + η) ≤
      (N : ℝ) * ((a : ℝ) ^ (-3 / 2 + η) * (b : ℝ) ^ (-3 / 2 + η)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmaxR : (0 : ℝ) < (max a b : ℕ) := by
    exact_mod_cast ha.trans_le (le_max_left a b)
  have habR : 0 < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  have hsqrt : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_pos.mpr habR
  have hroot : Real.sqrt ((a : ℝ) * (b : ℝ)) ≤ ((max a b : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hmaxR.le, ?_⟩
    have ham : (a : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_left a b
    have hbm : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    simpa only [pow_two] using mul_le_mul ham hbm hbR.le hmaxR.le
  have hcount : ((N / max a b : ℕ) : ℝ) ≤
      (N : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ)) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hsqrt hroot)
  have hid : (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
      ((a : ℝ) * (b : ℝ)) ^ (-1 + η) =
      (a : ℝ) ^ (-3 / 2 + η) * (b : ℝ) ^ (-3 / 2 + η) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg habR.le,
      ← Real.rpow_add habR,
      show -(1 / 2 : ℝ) + (-1 + η) = -3 / 2 + η by ring,
      Real.mul_rpow haR.le hbR.le]
  rw [Nat.cast_mul]
  calc
    _ ≤ ((N : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ))) *
        ((a : ℝ) * (b : ℝ)) ^ (-1 + η) :=
      mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg habR.le _)
    _ = (N : ℝ) * ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) *
        ((a : ℝ) * (b : ℝ)) ^ (-1 + η)) := by ring
    _ = _ := by rw [hid]

/-- The integer-cutoff form of `cov:twist-sum`, valid also for `N = 0`.
The constant is chosen before the cutoff. -/
theorem covariance_twist_sum_uniform {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
        (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η)) ≤ C * (N : ℝ) := by
  let Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-3 / 2 + η)
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-3 / 2 + η)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hZ : 0 ≤ Z := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨1 + Z ^ 2, by positivity, ?_⟩
  intro N
  have hpartial : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-3 / 2 + η)) ≤ Z :=
    hs.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hpartial₀ : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-3 / 2 + η) :=
    Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc
    _ = ∑ d ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (covarianceTwistQuotient d.1 d.2 : ℝ) ^ (-1 + η) :=
      (Finset.sum_product _ _ (fun d : ℕ × ℕ =>
        (covarianceTwistQuotient d.1 d.2 : ℝ) ^ (-1 + η))).symm
    _ ≤ ∑ ab ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        ((N / max ab.1 ab.2 : ℕ) : ℝ) * ((ab.1 * ab.2 : ℕ) : ℝ) ^ (-1 + η) :=
      covariance_twist_sum_le_gcd_box η N
    _ ≤ ∑ ab ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (N : ℝ) * ((ab.1 : ℝ) ^ (-3 / 2 + η) * (ab.2 : ℝ) ^ (-3 / 2 + η)) := by
      apply Finset.sum_le_sum
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact covariance_gcd_box_term_le N (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 η
    _ = (N : ℝ) * ((∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-3 / 2 + η)) *
        ∑ b ∈ Finset.Icc 1 N, (b : ℝ) ^ (-3 / 2 + η)) := by
      simp only [Finset.product_eq_sprod]
      rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (N : ℝ) * Z ^ 2 :=
      mul_le_mul_of_nonneg_left (by
        simpa only [pow_two] using mul_le_mul hpartial hpartial hpartial₀ hZ)
        (Nat.cast_nonneg N)
    _ ≤ (1 + Z ^ 2) * (N : ℝ) := by
      rw [mul_comm (N : ℝ) (Z ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) (Nat.cast_nonneg N)

theorem covariance_twist_sum_uniform_real_quotient {η : ℝ}
    (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
        ((d₁ : ℝ) * (d₂ : ℝ) / (d₁.gcd d₂ : ℝ) ^ 2) ^ (-1 + η)) ≤ C * (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := covariance_twist_sum_uniform hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro N
  simpa only [covarianceTwistQuotient_cast] using hbound N

/-- A real cutoff, interpreted by its natural floor, matches the
manuscript's summation over positive integers at most `X`. -/
theorem covariance_twist_sum_real_cutoff {η : ℝ}
    (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ d₁ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊X⌋₊,
        ((d₁ : ℝ) * (d₂ : ℝ) / (d₁.gcd d₂ : ℝ) ^ 2) ^ (-1 + η)) ≤ C * X := by
  obtain ⟨C, hC, hbound⟩ := covariance_twist_sum_uniform_real_quotient hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro X hX
  exact (hbound ⌊X⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : (0 : ℝ) ≤ X)) hC.le)

#print axioms covarianceTwistQuotient_eq
#print axioms covarianceTwistQuotient_cast
#print axioms covarianceGcdParameters_injective
#print axioms covarianceGcdParameters_mem
#print axioms covariance_twist_sum_le_gcd_box
#print axioms covariance_gcd_box_term_le
#print axioms covariance_twist_sum_uniform
#print axioms covariance_twist_sum_uniform_real_quotient
#print axioms covariance_twist_sum_real_cutoff

end EllipticFirstMoment
