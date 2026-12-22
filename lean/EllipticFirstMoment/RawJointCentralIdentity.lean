import EllipticFirstMoment.RawJointCentralBlock
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Returning the joint estimate to the original contour components

The central integral is expressed in sheared coordinates (u,t). The
actual contour formula uses (t2,t1). This file proves the change back
by Fubini and translation invariance, retaining its unit Jacobian.
The finite original coefficients and both inverse Mellin constants
are preserved exactly. No equality to an unrelated model integral
is introduced as a hypothesis.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open MeasureTheory DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- Fubini and translation for the precise shear u=t2+t1/3.
Integrability on the original coordinate plane is also a conclusion. -/
theorem integral_shear_third {F : ℝ × ℝ → ℂ}
    (hFm : StronglyMeasurable F) (hFi : Integrable F (volume.prod volume)) :
    Integrable (fun z : ℝ × ℝ => F (z.1 + z.2 / 3, z.2)) (volume.prod volume) ∧
      (∫ t₂ : ℝ, ∫ t₁ : ℝ, F (t₂ + t₁ / 3, t₁)) =
        ∫ z : ℝ × ℝ, F z ∂(volume.prod volume) := by
  let G : ℝ × ℝ → ℂ := fun z => F (z.1 + z.2 / 3, z.2)
  have hGm : StronglyMeasurable G := hFm.comp_measurable
    ((continuous_fst.add (continuous_snd.div_const 3)).prodMk continuous_snd).measurable
  have hGrow : ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun u : ℝ => G (u, t)) := by
    filter_upwards [hFi.prod_left_ae] with t ht
    exact (measurePreserving_add_right (volume : Measure ℝ) (t / 3)).integrable_comp_of_integrable ht
  have hGnorm : (fun t : ℝ => ∫ u : ℝ, ‖G (u, t)‖) =
      (fun t : ℝ => ∫ u : ℝ, ‖F (u, t)‖) := by
    funext t
    exact integral_add_right_eq_self (fun u : ℝ => ‖F (u, t)‖) (t / 3)
  have hGi : Integrable G (volume.prod volume) :=
    (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
      ⟨hGrow, hGnorm.symm ▸ hFi.integral_norm_prod_right⟩
  refine ⟨hGi, ?_⟩
  calc
    _ = ∫ t₁ : ℝ, ∫ t₂ : ℝ, F (t₂ + t₁ / 3, t₁) := integral_integral_swap hGi
    _ = ∫ t₁ : ℝ, ∫ u : ℝ, F (u, t₁) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t =>
        integral_add_right_eq_self (fun u : ℝ => F (u, t)) (t / 3))
    _ = _ := (integral_prod_symm F hFi).symm

/-- The already existing original central component, including the
outside k profile. This definition uses its literal contour formula. -/
noncomputable def originalCentralComponent {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) : ℂ := by
  exact if hq : 0 < c * x.1 ^ 2 / g then by
    letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
    exact (RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ) *
      rawPrincipalSignedCharacterComponent false w X Y ((x.1 : ℝ) / K)
        (if neg then -1 else 1) H P G x.2 ξ ψ (c * x.1 ^ 2) g e
        (if neg then -(x.1 : ℤ) else (x.1 : ℤ)) ε R b
  else 0

/-- A zero Gauss sum contributes zero to the original component before
any estimate or change of integration coordinates. -/
theorem originalCentralComponent_zero_of_gauss {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))
    (hq : 0 < c * x.1 ^ 2 / g)
    (hzero : ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar = 0) :
    originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x = 0 := by
  letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
  simp only [originalCentralComponent, dif_pos hq, rawPrincipalSignedCharacterComponent,
    Bool.coe_false, if_false, rawOriginalCharacterCoeff, hzero, mul_zero, zero_mul]

/-- Removing a zero outside frequency profile is exact as well. -/
theorem originalCentralComponent_zero_of_profile {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))
    (hzero : RawDyadic.positiveProfile ((x.1 : ℝ) / K) = 0) :
    originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x = 0 := by
  unfold originalCentralComponent
  split_ifs <;> simp only [hzero, Complex.ofReal_zero, zero_mul]

/-- The pointwise identity restores the actual Dirichlet L function,
the original filtered r polynomial and the original Mellin kernel. -/
theorem centralTerm_shear_eq_row {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))
    (hq : 0 < c * x.1 ^ 2 / g) (t₂ t₁ : ℝ) :
    letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
    letI : NeZero ((c * x.1 ^ 2 / g).lcm m) := ⟨Nat.lcm_ne_zero hq.ne' (NeZero.ne m)⟩
    centralTerm G ξ ψ e w X Y H P K neg ε b R x (t₂ + t₁ / 3) t₁ =
      centralCoefficient G ξ ψ e K neg ε x *
        rawSignedCharacterMellinRow w X Y ((x.1 : ℝ) / K) (if neg then -1 else 1)
          H P x.2 ξ ψ (c * x.1 ^ 2) (cubeDivisorRoot g * e)
          (if neg then -(x.1 : ℤ) else (x.1 : ℤ)) ε R b t₂ t₁ := by
  letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
  letI : NeZero ((c * x.1 ^ 2 / g).lcm m) := ⟨Nat.lcm_ne_zero hq.ne' (NeZero.ne m)⟩
  rw [centralTerm, transversePolynomial_eq,
    show t₂ + t₁ / 3 - t₁ / 3 = t₂ by ring]
  simp only [criticalL, dif_pos (show 0 < c * x.1 ^ 2 / g ∧ 0 < m from ⟨hq, NeZero.pos m⟩),
    dirichletCriticalL, originalPolynomial, rawSignedCharacterMellinRow, RawDyadic.actualMellinKernel]
  ring

/-- Returning one actual central term to its original contour integral.
The sole premise is the integrability supplied by the joint bound. -/
theorem originalCentralComponent_eq_integral {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))
    (hq : 0 < c * x.1 ^ 2 / g)
    (hi : Integrable (fun z : ℝ × ℝ =>
      centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) (volume.prod volume)) :
    originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x =
      ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        (∫ z : ℝ × ℝ, centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2
          ∂(volume.prod volume)) := by
  letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
  letI : NeZero ((c * x.1 ^ 2 / g).lcm m) := ⟨Nat.lcm_ne_zero hq.ne' (NeZero.ne m)⟩
  have hm : StronglyMeasurable (fun z : ℝ × ℝ =>
      centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) := by
    have hsingleton : centralIntegrand G ξ ψ e w X Y H P K neg ε b R {x} =
        (fun z : ℝ × ℝ => centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) := by
      funext z
      simp only [centralIntegrand, Finset.sum_singleton]
    rw [← hsingleton]
    exact centralIntegrand_stronglyMeasurable G ξ ψ e w X Y H P K neg ε b R {x}
  rw [← (integral_shear_third hm hi).2]
  simp_rw [centralTerm_shear_eq_row G ξ ψ e w X Y H P K neg ε b R x hq]
  simp only [integral_const_mul, originalCentralComponent, centralCoefficient, dif_pos hq,
    rawPrincipalSignedCharacterComponent, Bool.coe_false, if_false]
  ring

/-- Finite reassembly preserves the original coefficients and prefactor.
The individual integrability premises will be discharged with singleton
instances of central_integral_bound, not treated as analytic inputs. -/
theorem originalCentralComponent_sum_eq_integral {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)))
    (hq : ∀ x ∈ S, 0 < c * x.1 ^ 2 / g)
    (hi : ∀ x ∈ S, Integrable (fun z : ℝ × ℝ =>
      centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) (volume.prod volume)) :
    (∑ x ∈ S, originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x) =
      ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        (∫ z : ℝ × ℝ, centralIntegrand G ξ ψ e w X Y H P K neg ε b R S z
          ∂(volume.prod volume)) := by
  rw [show (fun z : ℝ × ℝ => centralIntegrand G ξ ψ e w X Y H P K neg ε b R S z) =
    (fun z : ℝ × ℝ => ∑ x ∈ S, centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) from rfl,
    integral_finsetSum S hi, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x hx =>
    originalCentralComponent_eq_integral G ξ ψ e w X Y H P K neg ε b R x (hq x hx) (hi x hx))

/-- The actual nonzero profile and Gauss support. Its complement is
removed by exact vanishing, without changing the original finite sum. -/
noncomputable def activeCentralSupport {c g : ℕ} (K : ℝ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) :
    Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) :=
  S.filter (fun x => RawDyadic.positiveProfile ((x.1 : ℝ) / K) ≠ 0 ∧
    ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0)

theorem originalCentralComponent_sum_eq_active {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)))
    (hq : ∀ x ∈ S, 0 < c * x.1 ^ 2 / g) :
    (∑ x ∈ S, originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x) =
      ∑ x ∈ activeCentralSupport K S,
        originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x := by
  unfold activeCentralSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs with h
  · rfl
  · by_cases hp : RawDyadic.positiveProfile ((x.1 : ℝ) / K) = 0
    · exact originalCentralComponent_zero_of_profile G ξ ψ e w X Y H P K neg ε b R x hp
    · have hg : ¬ ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0 :=
        fun hg => h ⟨hp, hg⟩
      obtain ⟨inst, hi⟩ := Classical.not_forall.mp hg
      letI := inst
      apply originalCentralComponent_zero_of_gauss G ξ ψ e w X Y H P K neg ε b R x (hq x hx)
      intro _
      exact not_not.mp hi

/-- The complete original central components obey the joint estimate.
All zero Gauss and profile branches are handled inside the proof. The
only analytic inputs are the two documented classical mean squares. -/
theorem original_central_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2) (B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → ∀ w : 𝓢(ℝ × ℝ, ℂ),
      ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ (c c₁ g e m : ℕ) [NeZero c] [NeZero g] [NeZero m],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ → (2 ^ 7 * 3 ^ 7).Coprime c₁ →
        Squarefree c₁ → 8 ∣ c → e ∣ c / c.gcd (cubeDivisorRoot g) →
        m = c / c.gcd (cubeDivisorRoot g) / e →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) (neg : Bool) (ε : ℤ),
        (ε = 1 ∨ ε = -1) →
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      let R₀ := 1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)
      let T₀ := longitudinalConstant * R₀
      ‖∑ x ∈ S, originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          P ^ (-(3 / 2 : ℝ)) * Real.sqrt ((H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) * P) /
          Real.sqrt R₀ * ((c : ℝ) * K ^ 2 / (g : ℝ)) ^ (-1 / 2 + δ) *
          Real.sqrt (K * ((16 * (c : ℝ) * K ^ 2 / (g : ℝ) * T₀) ^ (1 + δ))) *
          Real.sqrt (((c * g : ℕ) : ℝ) ^ δ * ((c : ℝ) ^ 2 * K ^ 4 * T₀ + P)) * A := by
  obtain ⟨U, C, hC, hbound⟩ := central_integral_bound hMS hLS hδ hδmax B
  refine ⟨U, C, hC, ?_⟩
  intro X Y hX hY w H P K hH hP hK c c₁ g e m _ _ _ hc hc₁ hcop hsf hc8 he hm
    G hG ξ ψ neg ε hε S hpos hdiv R hR b A hA hb
  let S₀ := activeCentralSupport K S
  have hsub : S₀ ⊆ S := Finset.filter_subset _ _
  have hpos₀ (x) (hx : x ∈ S₀) := hpos x (hsub hx)
  have hdiv₀ (x) (hx : x ∈ S₀) := hdiv x (hsub hx)
  have hprof₀ (x) (hx : x ∈ S₀) : RawDyadic.positiveProfile ((x.1 : ℝ) / K) ≠ 0 :=
    (Finset.mem_filter.mp hx).2.1
  have hgauss₀ (x) (hx : x ∈ S₀) :
      ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0 :=
    (Finset.mem_filter.mp hx).2.2
  have hq (x) (hx : x ∈ S) : 0 < c * x.1 ^ 2 / g :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos c) (pow_pos (hpos x hx) 2))
      (hdiv x hx)) (NeZero.pos g)
  have hall := hbound X Y hX hY w H P K hH hP hK c c₁ g e m hc hc₁ hcop hsf hc8 he hm
    G hG ξ ψ neg ε hε S₀ hpos₀ hdiv₀ hprof₀ hgauss₀ R hR b A hA hb
  have hi (x) (hx : x ∈ S₀) : Integrable (fun z : ℝ × ℝ =>
      centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) (volume.prod volume) := by
    have hs := hbound X Y hX hY w H P K hH hP hK c c₁ g e m hc hc₁ hcop hsf hc8 he hm
      G hG ξ ψ neg ε hε {x}
      (fun y hy => by simpa only [Finset.mem_singleton.mp hy] using hpos₀ x hx)
      (fun y hy => by simpa only [Finset.mem_singleton.mp hy] using hdiv₀ x hx)
      (fun y hy => by simpa only [Finset.mem_singleton.mp hy] using hprof₀ x hx)
      (by
        intro y hy inst
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst y
        exact @hgauss₀ x hx inst) R hR b A hA hb
    have hsingleton : centralIntegrand G ξ ψ e w X Y H P K neg ε b R {x} =
        (fun z : ℝ × ℝ => centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2) := by
      funext z
      simp only [centralIntegrand, Finset.sum_singleton]
    rw [← hsingleton]
    exact hs.1
  rw [originalCentralComponent_sum_eq_active G ξ ψ e w X Y H P K neg ε b R S hq,
    originalCentralComponent_sum_eq_integral G ξ ψ e w X Y H P K neg ε b R S₀
      (fun x hx => hq x (hsub hx)) hi]
  exact hall.2

#print axioms integral_shear_third
#print axioms originalCentralComponent
#print axioms originalCentralComponent_zero_of_gauss
#print axioms originalCentralComponent_zero_of_profile
#print axioms centralTerm_shear_eq_row
#print axioms originalCentralComponent_eq_integral
#print axioms originalCentralComponent_sum_eq_integral
#print axioms activeCentralSupport
#print axioms originalCentralComponent_sum_eq_active
#print axioms original_central_bound

end EllipticFirstMoment.RawJoint
