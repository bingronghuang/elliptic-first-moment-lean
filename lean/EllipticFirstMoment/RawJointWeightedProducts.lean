import EllipticFirstMoment.RawJointCentralRange
import EllipticFirstMoment.DirichletWeightedVertical
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Whole-axis joint products at the actual longitudinal scale

The actual joint Cauchy estimate is applied on every enlarged interval
[-T0 U,T0 U]. The existing proved dyadic-shell theorem is applied only
after this rescaling. It supplies integrability and the full integral,
with a fixed factor nine. T0>=1 is arbitrary, so T0=1+R is admissible.
No tail estimate or integrability conclusion is passed in as a premise.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical

private theorem scaled_weighted_integral {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T₀ B : ℝ} (hT₀ : 0 < T₀)
    (hbound : ∀ U : ℝ, 1 ≤ U →
      (∫ t : ℝ in Set.Icc (-(T₀ * U)) (T₀ * U), f t) ≤ B * U ^ 2) :
    Integrable (fun t : ℝ => (1 + |t / T₀|) ^ (-3 : ℝ) * f t) ∧
      (∫ t : ℝ, (1 + |t / T₀|) ^ (-3 : ℝ) * f t) ≤ 9 * B := by
  have hscaled (U : ℝ) (hU : 1 ≤ U) :
      (∫ t : ℝ in Set.Icc (-U) U, f (T₀ * t)) ≤ (B / T₀) * U ^ (2 : ℝ) := by
    have hU0 : 0 < U := zero_lt_one.trans_le hU
    have heq : (∫ t : ℝ in Set.Icc (-U) U, f (T₀ * t)) =
        T₀⁻¹ * ∫ t : ℝ in Set.Icc (-(T₀ * U)) (T₀ * U), f t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -U ≤ U),
        intervalIntegral.integral_comp_mul_left f hT₀.ne', mul_neg,
        intervalIntegral.integral_of_le (by nlinarith : -(T₀ * U) ≤ T₀ * U),
        ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
    rw [heq, Real.rpow_two]
    have hh := mul_le_mul_of_nonneg_left (hbound U hU) (inv_nonneg.mpr hT₀.le)
    convert hh using 1 <;> ring
  obtain ⟨hint, htotal⟩ := WeightedVertical.integrable_weighted_of_interval_bound
    (hf.comp (continuous_const.mul continuous_id)) (fun t => hf0 (T₀ * t))
    (a := 2) (δ := 1) (by norm_num) (by norm_num) hscaled
  let g : ℝ → ℝ := fun t => (1 + |t / T₀|) ^ (-3 : ℝ) * f t
  have hcomp (t : ℝ) : g (T₀ * t) = (1 + |t|) ^ (-3 : ℝ) * f (T₀ * t) := by
    dsimp only [g]
    have heq : T₀ * t / T₀ = t := by field_simp [hT₀.ne']
    rw [heq]
  have hgi : Integrable (fun t : ℝ => g (T₀ * t)) := by
    simpa only [hcomp, Function.comp_apply, Pi.mul_apply, id_eq,
      show (-2 - 1 : ℝ) = -3 by norm_num] using hint
  have hgt : (∫ t : ℝ, g (T₀ * t)) ≤ 9 * (B / T₀) := by
    simp only [hcomp]
    convert htotal using 1 <;> norm_num <;> ring
  refine ⟨(integrable_comp_mul_left_iff g hT₀.ne').mp hgi, ?_⟩
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hT₀), smul_eq_mul] at hgt
  have hh := mul_le_mul_of_nonneg_left hgt hT₀.le
  convert hh using 1 <;> field_simp [hT₀.ne'] <;> ring

private theorem product_shape_scale_le {K Q W V P T U η : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (hη : η ≤ 1) :
    Real.sqrt (K * (Q * (T * U)) ^ (1 + η)) * Real.sqrt (W * (V * (T * U) + P)) ≤
      (Real.sqrt (K * (Q * T) ^ (1 + η)) * Real.sqrt (W * (V * T + P))) * U ^ 2 := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hpow : (Q * (T * U)) ^ (1 + η) ≤ (Q * T) ^ (1 + η) * U ^ 2 := by
    rw [show Q * (T * U) = (Q * T) * U by ring, Real.mul_rpow (mul_nonneg hQ hT) hU0]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hU (show 1 + η ≤ 2 by linarith))
      (Real.rpow_nonneg (mul_nonneg hQ hT) _)
  have hfirst : Real.sqrt (K * (Q * (T * U)) ^ (1 + η)) ≤
      Real.sqrt (K * (Q * T) ^ (1 + η)) * U := by
    calc
      _ ≤ Real.sqrt ((K * (Q * T) ^ (1 + η)) * U ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hK
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hU0]
  have hUsq : U ≤ U ^ 2 := by nlinarith
  have hUone : 1 ≤ U ^ 2 := hU.trans hUsq
  have hsecond : Real.sqrt (W * (V * (T * U) + P)) ≤
      Real.sqrt (W * (V * T + P)) * U := by
    calc
      _ ≤ Real.sqrt ((W * (V * T + P)) * U ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hh := add_le_add
          (mul_le_mul_of_nonneg_left hUsq (mul_nonneg hV hT))
          (mul_le_mul_of_nonneg_left hUone hP)
        have hw := mul_le_mul_of_nonneg_left hh hW
        convert hw using 1 <;> ring
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hU0]
  have hh := mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (by positivity)
  convert hh using 1 <;> ring

/-- The actual nonnegative product family on a fixed transverse line. -/
noncomputable def productSum {c g m : ℕ} [NeZero c]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) (neg : Bool)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) (u t : ℝ) : ℝ :=
  ∑ x ∈ S, ‖criticalL ξ x t‖ * ‖transversePolynomial neg ψ b R u x t‖

theorem productSum_continuous {c g m : ℕ} [NeZero c]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) (neg : Bool)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) (u : ℝ) :
    Continuous (productSum ξ ψ neg b R S u) :=
  continuous_finsetSum S (fun x _ => (criticalL_continuous ξ x).norm.mul
    (transversePolynomial_continuous neg ψ b R u x).norm)

theorem productSum_nonneg {c g m : ℕ} [NeZero c]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) (neg : Bool)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) (u t : ℝ) :
    0 ≤ productSum ξ ψ neg b R S u t :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The full actual joint product is integrable with cubic decay at T0,
uniformly in the transverse frequency. In particular the conclusion
includes every longitudinal tail, rather than a bounded central range. -/
theorem product_weighted_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c c₁ g e : ℕ) [NeZero c] [NeZero g],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ → 8 ∣ c →
        e ∣ c / c.gcd (cubeDivisorRoot g) →
      ∀ (ξ : DirichletCharacter ℂ (c / c.gcd (cubeDivisorRoot g) / e))
        (ψ : DirichletCharacter ℂ c) (neg : Bool),
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
        (∀ x ∈ S, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0) →
      ∀ K P T₀ : ℝ, 0 < K → 0 < P → 1 ≤ T₀ → (∀ x ∈ S, (x.1 : ℝ) ≤ 4 * K) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) → ∀ u : ℝ,
      Integrable (fun t : ℝ => (1 + |t / T₀|) ^ (-3 : ℝ) * productSum ξ ψ neg b R S u t) ∧
      (∫ t : ℝ, (1 + |t / T₀|) ^ (-3 : ℝ) * productSum ξ ψ neg b R S u t) ≤
        C * Real.sqrt (K * (((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T₀) ^ (1 + η))) *
          Real.sqrt (((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T₀ + P)) * A := by
  obtain ⟨C₀, hC₀, hrange⟩ := product_interval_bound hMS hLS hη
  refine ⟨9 * C₀, by positivity, ?_⟩
  intro c c₁ g e _ _ hc hc₁ hcop hsf hc8 he ξ ψ neg S hpos hdiv hgauss
    K P T₀ hK hP hT₀ hsize R hR b A hA hb u
  have hTpos : 0 < T₀ := zero_lt_one.trans_le hT₀
  let M := C₀ * Real.sqrt (K * (((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T₀) ^ (1 + η))) *
    Real.sqrt (((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T₀ + P)) * A
  have hbound (U : ℝ) (hU : 1 ≤ U) :
      (∫ t : ℝ in Set.Icc (-(T₀ * U)) (T₀ * U), productSum ξ ψ neg b R S u t) ≤ M * U ^ 2 := by
    have hTU : 1 ≤ T₀ * U := hT₀.trans (le_mul_of_one_le_right hTpos.le hU)
    have hh := hrange c c₁ g e hc hc₁ hcop hsf hc8 he ξ ψ neg S hpos hdiv hgauss
      K P (T₀ * U) hK hP hTU hsize R hR b A hA hb u
    have hInt :
        (∫ t : ℝ in Set.Icc (-(T₀ * U)) (T₀ * U), productSum ξ ψ neg b R S u t) =
        ∑ x ∈ S, ∫ t : ℝ in Set.Icc (-(T₀ * U)) (T₀ * U),
          ‖criticalL ξ x t‖ * ‖transversePolynomial neg ψ b R u x t‖ :=
      integral_finsetSum S (fun x _ => ((criticalL_continuous ξ x).norm.mul
        (transversePolynomial_continuous neg ψ b R u x).norm).integrableOn_Icc)
    rw [hInt]
    apply hh.trans
    have hshape := product_shape_scale_le hK.le
      (show 0 ≤ 16 * (c : ℝ) * K ^ 2 / (g : ℝ) by positivity)
      (show 0 ≤ ((c * g : ℕ) : ℝ) ^ η by positivity)
      (show 0 ≤ (c : ℝ) ^ 2 * K ^ 4 by positivity) hP.le hTpos.le hU hη1
    have hh' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hshape hC₀.le) hA
    dsimp only [M]
    convert hh' using 1 <;> ring
  obtain ⟨hint, htotal⟩ := scaled_weighted_integral
    (productSum_continuous ξ ψ neg b R S u) (productSum_nonneg ξ ψ neg b R S u) hTpos hbound
  refine ⟨hint, ?_⟩
  convert htotal using 1 <;> dsimp only [M] <;> ring

#print axioms productSum
#print axioms productSum_continuous
#print axioms productSum_nonneg
#print axioms product_weighted_bound

end EllipticFirstMoment.RawJoint
