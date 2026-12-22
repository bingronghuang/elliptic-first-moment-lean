import EllipticFirstMoment.RawJointMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Joint Cauchy on the actual transverse Mellin lines

The r frequency is u-t/3, with the exact Jacobian factor three.
The same finite family occurs in both moments. Cauchy is applied in
the character-frequency family and the longitudinal integration
variable before estimating either moment. No joint estimate or
integrability statement is an input to the exported range theorem.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical

theorem criticalL_continuous {c g m : ℕ} (ξ : DirichletCharacter ℂ m)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) :
    Continuous (criticalL ξ x) := by
  unfold criticalL
  split_ifs with h
  · letI : NeZero (c * x.1 ^ 2 / g) := ⟨h.1.ne'⟩
    letI : NeZero m := ⟨h.2.ne'⟩
    letI : NeZero ((c * x.1 ^ 2 / g).lcm m) := ⟨Nat.lcm_ne_zero h.1.ne' h.2.ne'⟩
    exact dirichletCriticalL_continuous _
  · exact continuous_const

theorem originalPolynomial_continuous {c g : ℕ} [NeZero c]
    (neg : Bool) (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) :
    Continuous (originalPolynomial neg ψ b R x) :=
  dirichletPolynomial_continuous _ _ _

/-- The actual second Mellin frequency u-t/3, with u fixed. -/
noncomputable def transversePolynomial {c g : ℕ} [NeZero c]
    (neg : Bool) (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (u : ℝ) (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (t : ℝ) : ℂ :=
  originalPolynomial neg ψ b R x
    ((1 / 2 : ℂ) + (u : ℂ) * Complex.I + ((-t / 3 : ℝ) : ℂ) * Complex.I)

theorem transversePolynomial_eq {c g : ℕ} [NeZero c]
    (neg : Bool) (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (u : ℝ) (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (t : ℝ) :
    transversePolynomial neg ψ b R u x t =
      originalPolynomial neg ψ b R x
        ((1 / 2 : ℂ) + ((u - t / 3 : ℝ) : ℂ) * Complex.I) := by
  unfold transversePolynomial
  congr 1
  push_cast
  ring

theorem transversePolynomial_continuous {c g : ℕ} [NeZero c]
    (neg : Bool) (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (u : ℝ) (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) :
    Continuous (transversePolynomial neg ψ b R u x) := by
  unfold transversePolynomial
  exact (originalPolynomial_continuous neg ψ b R x).comp
    (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.neg.div_const 3)).mul continuous_const))

private theorem reflected_third_integral_le {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t : ℝ in Set.Icc (-T) T, f (-t / 3)) ≤
      3 * ∫ t : ℝ in Set.Icc (-T) T, f t := by
  have hsmall : -T / 3 ≤ T / 3 := by linarith
  have heq : (∫ t : ℝ in Set.Icc (-T) T, f (-t / 3)) =
      3 * ∫ t : ℝ in Set.Icc (-T / 3) (T / 3), f t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc
      _ = ∫ t in (-T)..T, (fun z => f (z / 3)) (-t) := rfl
      _ = ∫ t in (-T)..T, f (t / 3) := by
        simpa only [neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun z => f (z / 3)))
      _ = (3 : ℝ) • ∫ t in (-T / 3)..(T / 3), f t :=
        intervalIntegral.integral_comp_div f (by norm_num : (3 : ℝ) ≠ 0)
      _ = _ := by
        rw [intervalIntegral.integral_of_le hsmall, ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
  apply setIntegral_mono_set hf.integrableOn_Icc (Filter.Eventually.of_forall hf0)
  exact Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem integral_norm_mul_norm_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    (∫ t : ℝ in Set.Icc (-T) T, ‖f t‖ * ‖g t‖) ≤
      Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖f t‖ ^ 2) *
        Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖g t‖ ^ 2) := by
  have hfp : MemLp f 2 (volume.restrict (Set.Icc (-T) T)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (hf.norm.pow 2).integrableOn_Icc
  have hgp : MemLp g 2 (volume.restrict (Set.Icc (-T) T)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      (hg.norm.pow 2).integrableOn_Icc
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq
    (show MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (-T) T)) by simpa using hfp)
    (show MemLp g (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (-T) T)) by simpa using hgp)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hh

private theorem joint_cauchy {ι : Type*} (S : Finset ι) (L D : ι → ℝ → ℂ)
    (hL : ∀ x ∈ S, Continuous (L x)) (hD : ∀ x ∈ S, Continuous (D x)) (T : ℝ) :
    (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T, ‖L x t‖ * ‖D x t‖) ≤
      Real.sqrt (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T, ‖L x t‖ ^ 2) *
        Real.sqrt (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T, ‖D x t‖ ^ 2) := by
  calc
    _ ≤ ∑ x ∈ S,
        Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖L x t‖ ^ 2) *
          Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖D x t‖ ^ 2) :=
      Finset.sum_le_sum (fun x hx => integral_norm_mul_norm_le (hL x hx) (hD x hx) T)
    _ ≤ Real.sqrt (∑ x ∈ S, (Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖L x t‖ ^ 2)) ^ 2) *
        Real.sqrt (∑ x ∈ S, (Real.sqrt (∫ t : ℝ in Set.Icc (-T) T, ‖D x t‖ ^ 2)) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S _ _
    _ = _ := by
      simp only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- Cauchy in the joint actual family and longitudinal variable. The
only premises from outside the project are the two named classical
moments. The arbitrary transverse translation u is uniform. -/
theorem product_interval_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {η : ℝ} (hη : 0 < η) :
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
      ∀ K P T : ℝ, 0 < K → 0 < P → 1 ≤ T → (∀ x ∈ S, (x.1 : ℝ) ≤ 4 * K) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) → ∀ u : ℝ,
      (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T,
        ‖criticalL ξ x t‖ * ‖transversePolynomial neg ψ b R u x t‖) ≤
        C * Real.sqrt (K * (((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T) ^ (1 + η))) *
          Real.sqrt (((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P)) * A := by
  obtain ⟨C_L, hC_L, hLm⟩ := criticalL_joint_moment hMS (2 ^ 7 * 3 ^ 7) (by norm_num) hη
  obtain ⟨C_D, hC_D, hDm⟩ := originalPolynomial_joint_moment hLS hη
  refine ⟨Real.sqrt C_L * Real.sqrt (3 * C_D), by positivity, ?_⟩
  intro c c₁ g e _ _ hc hc₁ hcop hsf hc8 he ξ ψ neg S hpos hdiv hgauss
    K P T hK hP hT hsize R hR b A hA hb u
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL := hLm c c₁ g e hc hc₁ hcop hsf (NeZero.pos g) he ξ S hpos hdiv K T hK hT hsize
  let z : ℂ := (1 / 2 : ℂ) + (u : ℂ) * Complex.I
  have hz : z.re = 1 / 2 := by simp [z]
  have hD := hDm c c₁ g hc hsf hc8 neg ψ S hpos hdiv hgauss
    K P T hK hP hT hsize R hR b A hA hb z hz
  have hDthird :
      (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T, ‖transversePolynomial neg ψ b R u x t‖ ^ 2) ≤
        3 * (C_D * ((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P) * A ^ 2) := by
    calc
      _ ≤ ∑ x ∈ S, 3 * ∫ t : ℝ in Set.Icc (-T) T,
          ‖originalPolynomial neg ψ b R x (z + (t : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        exact reflected_third_integral_le
          (((originalPolynomial_continuous neg ψ b R x).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2)
          (fun _ => sq_nonneg _) hT0
      _ = 3 * ∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T,
          ‖originalPolynomial neg ψ b R x (z + (t : ℂ) * Complex.I)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by norm_num)
  have hCauchy := joint_cauchy S (criticalL ξ) (transversePolynomial neg ψ b R u)
    (fun x _ => criticalL_continuous ξ x)
    (fun x _ => transversePolynomial_continuous neg ψ b R u x) T
  have hroots := mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hDthird)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply hCauchy.trans (hroots.trans_eq _)
  have hleft : C_L * K * (((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T) ^ (1 + η)) =
      C_L * (K * (((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T) ^ (1 + η))) := by ring
  have hright : 3 * (C_D * ((c * g : ℕ) : ℝ) ^ η *
      ((c : ℝ) ^ 2 * K ^ 4 * T + P) * A ^ 2) =
      (3 * C_D) * ((((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P)) * A ^ 2) := by ring
  rw [hleft, hright, Real.sqrt_mul hC_L.le, Real.sqrt_mul (by positivity : 0 ≤ 3 * C_D),
    Real.sqrt_mul (by positivity : 0 ≤ ((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P)),
    Real.sqrt_sq hA]
  ring

#print axioms criticalL_continuous
#print axioms originalPolynomial_continuous
#print axioms transversePolynomial
#print axioms transversePolynomial_eq
#print axioms transversePolynomial_continuous
#print axioms product_interval_bound

end EllipticFirstMoment.RawJoint
