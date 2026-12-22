import EllipticFirstMoment.IntegerBox
import EllipticFirstMoment.RawGcdBranches
import EllipticFirstMoment.RealDyadicLargeSieve
import EllipticFirstMoment.SquarefreeGauss

set_option autoImplicit false

/-! # Finite absolute sums in an actual raw gcd branch

The nonzero signed h frequencies divisible by d₀e have at most
8H/(d₀e) elements on the support |h| ≤ 4H. No additive constant
is inserted, so branches shorter than one retain the denominator.
The original two gcd conditions imply the required divisibility.
The finite r coefficients keep their sharp endpoints and divisor bound.

This file supplies a counting and absolute-sum step. Identifying the
actual principal character block with this sum remains a separate step.
Development source: compilation and axiom audit pending.
-/

namespace EllipticFirstMoment

open scoped BigOperators
open Finset

/-- The actual coefficient b′ has the same magnitude as b on the
squarefree support in the original Poisson formula. -/
theorem raw_normalized_gauss_coefficient_norm (r : ℕ) [NeZero r]
    (hr : Squarefree r) (h6 : r.Coprime 6) (b : ℂ) :
    ‖b * ((ArithmeticFunction.moebius r : ℂ) *
      gaussSum (jacobiChar r) ZMod.stdAddChar / (Real.sqrt r : ℂ))‖ = ‖b‖ := by
  have hroot : Real.sqrt (r : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos r)).ne'
  have hmu : ‖(ArithmeticFunction.moebius r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr
  rw [norm_mul, norm_div, norm_mul, hmu,
    norm_jacobi_gaussSum_squarefree r hr h6,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    one_mul, div_self hroot, mul_one]

theorem raw_divisible_frequency_card {H : ℝ} (hH : 0 ≤ H)
    {L : ℕ} (hL : 0 < L) (S : Finset ℤ)
    (hzero : ∀ h ∈ S, h ≠ 0)
    (hsize : ∀ h ∈ S, |(h : ℝ)| ≤ 4 * H)
    (hdiv : ∀ h ∈ S, (L : ℤ) ∣ h) :
    (S.card : ℝ) ≤ 8 * H / (L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hrecon (h : ℤ) (hh : h ∈ S) :
      (h / (L : ℤ)) * (L : ℤ) = h := Int.ediv_mul_cancel (hdiv h hh)
  have hinj : Set.InjOn (fun h : ℤ => h / (L : ℤ)) (S : Set ℤ) := by
    intro h hh k hk heq
    calc
      h = (h / (L : ℤ)) * (L : ℤ) := (hrecon h hh).symm
      _ = (k / (L : ℤ)) * (L : ℤ) := congrArg (fun z : ℤ => z * L) heq
      _ = k := hrecon k hk
  have hcard := Finset.card_image_of_injOn hinj
  have hnz : ∀ z ∈ S.image (fun h => h / (L : ℤ)), z ≠ 0 := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    intro heq
    apply hzero h hh
    rw [← hrecon h hh, heq, zero_mul]
  have hbound : ∀ z ∈ S.image (fun h => h / (L : ℤ)),
      |(z : ℝ)| ≤ 4 * H / (L : ℝ) := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    apply (le_div_iff₀ hLR).mpr
    have he : ((h / (L : ℤ) : ℤ) : ℝ) * (L : ℝ) = (h : ℝ) := by
      exact_mod_cast hrecon h hh
    have habs := congrArg abs he
    rw [abs_mul, abs_of_pos hLR] at habs
    rw [habs]
    exact hsize h hh
  have hc := integer_box_card_nonzero_le (div_nonneg (by positivity) hLR.le)
    (S.image (fun h => h / (L : ℤ))) hnz hbound
  rw [hcard] at hc
  convert hc using 1 <;> ring

/-- Both gcd conditions imply d₀e divides the original signed h. -/
theorem raw_two_gcd_branch_divisible {Q c d e : ℕ} (hd : 0 < d) (h : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d)
    (he : Int.gcd (h / (cubeDivisorRoot d : ℤ))
      ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e) :
    ((cubeDivisorRoot d * e : ℕ) : ℤ) ∣ h := by
  have hediv : (e : ℤ) ∣ h / (cubeDivisorRoot d : ℤ) := by
    have hgd := Int.gcd_dvd_left (h / (cubeDivisorRoot d : ℤ))
      ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ)
    rw [he] at hgd
    exact hgd
  obtain ⟨z, hz⟩ := hediv
  refine ⟨z, ?_⟩
  calc
    h = (cubeDivisorRoot d : ℤ) * (h / (cubeDivisorRoot d : ℤ)) :=
      (raw_int_gcd_branch_reconstruct hd h hgcd).symm
    _ = _ := by rw [hz, Nat.cast_mul]; ring

theorem raw_two_gcd_branch_card {Q c d e : ℕ} (hd : 0 < d) (hepos : 0 < e)
    {H : ℝ} (hH : 0 ≤ H) (S : Finset ℤ)
    (hzero : ∀ h ∈ S, h ≠ 0) (hsize : ∀ h ∈ S, |(h : ℝ)| ≤ 4 * H) :
    ((S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d ∧
      Int.gcd (h / (cubeDivisorRoot d : ℤ))
        ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e)).card : ℝ) ≤
      8 * H / ((cubeDivisorRoot d * e : ℕ) : ℝ) := by
  apply raw_divisible_frequency_card hH (Nat.mul_pos (cubeDivisorRoot_pos d) hepos)
  · intro h hh
    exact hzero h (Finset.mem_filter.mp hh).1
  · intro h hh
    exact hsize h (Finset.mem_filter.mp hh).1
  · intro h hh
    exact raw_two_gcd_branch_divisible hd h
      (Finset.mem_filter.mp hh).2.1 (Finset.mem_filter.mp hh).2.2

theorem raw_positive_dyadic_card {P : ℝ} (hP : 0 < P) (R : Finset ℕ)
    (hR : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) :
    (R.card : ℝ) ≤ 2 * P := by
  have hc : R.card ≤ ⌊2 * P⌋₊ := by
    simpa using Finset.card_le_card (real_dyadic_subset_Icc_floor hP R hR)
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem raw_divisor_weighted_dyadic_norm_sum (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 0 < P → ∀ R : Finset ℕ,
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ b : ℕ → ℂ, (∀ r ∈ R, ‖b r‖ ≤ (r.divisors.card : ℝ) ^ D) →
      (∑ r ∈ R, ‖b r‖) ≤ C * P ^ (1 + η) := by
  obtain ⟨B, hB, hdiv⟩ := card_divisors_pow_subpolynomial D hη
  refine ⟨2 * B * (2 : ℝ) ^ η, by positivity, ?_⟩
  intro P hP R hR b hb
  have hpoint (r : ℕ) (hr : r ∈ R) : ‖b r‖ ≤ B * (2 * P) ^ η := by
    have hrpos : 0 < r := Nat.cast_pos.mp (hP.trans (hR r hr).1)
    exact (hb r hr).trans ((hdiv r hrpos).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg r) (hR r hr).2 hη.le) hB.le))
  calc
    _ ≤ ∑ _r ∈ R, B * (2 * P) ^ η := Finset.sum_le_sum hpoint
    _ = (R.card : ℝ) * (B * (2 * P) ^ η) := by simp
    _ ≤ (2 * P) * (B * (2 * P) ^ η) :=
      mul_le_mul_of_nonneg_right (raw_positive_dyadic_card hP R hR) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP.le,
        Real.rpow_add hP, Real.rpow_one]
      ring

/-- The finite absolute h,r sum retains its actual divisibility gain.
F contains the amplitude and bounded variable character factors. -/
theorem raw_principal_finite_absolute_sum (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H P M : ℝ), 0 ≤ H → 0 < P → 0 ≤ M →
      ∀ (L : ℕ), 0 < L → ∀ (S : Finset ℤ) (R : Finset ℕ),
      (∀ h ∈ S, h ≠ 0 ∧ |(h : ℝ)| ≤ 4 * H ∧ (L : ℤ) ∣ h) →
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ (b : ℕ → ℂ), (∀ r ∈ R, ‖b r‖ ≤ (r.divisors.card : ℝ) ^ D) →
      ∀ F : ℤ → ℕ → ℂ, (∀ h ∈ S, ∀ r ∈ R, ‖F h r‖ ≤ M) →
      ‖((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ∑ h ∈ S, ∑ r ∈ R, b r * F h r‖ ≤
        C * M * (H / (L : ℝ)) * P ^ (-(1 / 2 : ℝ) + η) := by
  obtain ⟨B, hB, hsum⟩ := raw_divisor_weighted_dyadic_norm_sum D hη
  refine ⟨8 * B, by positivity, ?_⟩
  intro H P M hH hP hM L hL S R hS hR b hb F hF
  have hcard := raw_divisible_frequency_card hH hL S
    (fun h hh => (hS h hh).1) (fun h hh => (hS h hh).2.1)
    (fun h hh => (hS h hh).2.2)
  have hinner (h : ℤ) (hh : h ∈ S) :
      ‖∑ r ∈ R, b r * F h r‖ ≤ M * (B * P ^ (1 + η)) := by
    calc
      _ ≤ ∑ r ∈ R, ‖b r * F h r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ R, ‖b r‖ * M := Finset.sum_le_sum (fun r hr => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hF h hh r hr) (norm_nonneg _))
      _ = M * ∑ r ∈ R, ‖b r‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum P hP R hR b hb) hM
  have htotal : ‖∑ h ∈ S, ∑ r ∈ R, b r * F h r‖ ≤
      (8 * H / (L : ℝ)) * (M * (B * P ^ (1 + η))) := by
    calc
      _ ≤ ∑ h ∈ S, ‖∑ r ∈ R, b r * F h r‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ S, M * (B * P ^ (1 + η)) := Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * (M * (B * P ^ (1 + η))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hP.le _)]
  calc
    _ ≤ P ^ (-(3 / 2 : ℝ)) *
        ((8 * H / (L : ℝ)) * (M * (B * P ^ (1 + η)))) :=
      mul_le_mul_of_nonneg_left htotal (Real.rpow_nonneg hP.le _)
    _ = (8 * B) * M * (H / (L : ℝ)) *
        (P ^ (-(3 / 2 : ℝ)) * P ^ (1 + η)) := by ring
    _ = _ := by rw [← Real.rpow_add hP]; congr 2 <;> ring

#print axioms raw_normalized_gauss_coefficient_norm
#print axioms raw_divisible_frequency_card
#print axioms raw_two_gcd_branch_divisible
#print axioms raw_two_gcd_branch_card
#print axioms raw_positive_dyadic_card
#print axioms raw_divisor_weighted_dyadic_norm_sum
#print axioms raw_principal_finite_absolute_sum

end EllipticFirstMoment
