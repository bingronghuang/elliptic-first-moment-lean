import EllipticFirstMoment.RawJointWeightedProducts
import EllipticFirstMoment.RawJointKernelBound
import EllipticFirstMoment.RawPrincipalMellinIdentity
import EllipticFirstMoment.DirichletGaussWeight

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The actual central joint block at fixed Fourier data

The integrand retains the original signed Fourier and Gauss coefficient,
the actual inverse cubic L function, the original filtered r polynomial,
and the proved Mellin kernel. Its coordinates are (u,t), with t1=t and
t2=u-t/3. All frequency profiles remain in the original coefficient.

The only external estimates are the recorded Dirichlet mean square and
Gallagher hybrid large sieve. All finite supports and integrability
statements are treated for the actual integrand below.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical SchwartzMap

/-- The original constant character coefficient and both frequency signs,
including the original outside k profile; zero at invalid q. -/
noncomputable def centralCoefficient {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (K : ℝ) (neg : Bool) (ε : ℤ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) : ℂ := by
  exact if hq : 0 < c * x.1 ^ 2 / g then by
    letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
    let k : ℤ := if neg then -(x.1 : ℤ) else (x.1 : ℤ)
    exact (RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ) *
      (rawOriginalCharacterCoeff G (cubeDivisorRoot g) e (cubeDivisorRoot g ^ 3 / g) k x.2 ξ ψ *
        ((star (x.2 (ε : ZMod (c * x.1 ^ 2 / g)))) ^ 3 * ξ (ε : ZMod m)))
  else 0

/-- The literal central term on the sheared Mellin coordinates. -/
noncomputable def centralTerm {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (u t : ℝ) : ℂ :=
  centralCoefficient G ξ ψ e K neg ε x *
    RawDyadic.actualMellinKernel w X Y ((x.1 : ℝ) / K) (ε : ℝ) (if neg then -1 else 1)
      (H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) P
      (rawSignedPhaseDenominator (c * x.1 ^ 2) (cubeDivisorRoot g * e) ε)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      ((1 / 2 : ℂ) + ((u - t / 3 : ℝ) : ℂ) * Complex.I) *
    criticalL ξ x t * transversePolynomial neg ψ b R u x t

noncomputable def centralIntegrand {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) (z : ℝ × ℝ) : ℂ :=
  ∑ x ∈ S, centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2

private theorem fourier_norm_le_one {c m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (D : ℕ) (k : ℤ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) :
    ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹)‖ ≤ 1 := by
  have hterm (u : (ZMod m)ˣ × (ZMod c)ˣ) :
      ‖signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤ 1 := by
    have hF : ‖signedSampledPeriodicFourier G D k u‖ ≤ 1 :=
      normalizedPeriodicFourier_norm_le_one G hG _ _
    have hχ : ‖unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤ 1 := by
      rw [unitCharacterKernel, norm_mul]
      exact (mul_le_mul ((ξ⁻¹).norm_le_one _) ((ψ⁻¹).norm_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    exact (mul_le_mul hF hχ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hnum : ‖∑ u : (ZMod m)ˣ × (ZMod c)ˣ,
      signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ ≤
      ((m.totient * c.totient : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ u : (ZMod m)ˣ × (ZMod c)ˣ,
          ‖signedSampledPeriodicFourier G D k u * unitCharacterKernel (ξ⁻¹, ψ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ _u : (ZMod m)ˣ × (ZMod c)ˣ, (1 : ℝ) := Finset.sum_le_sum (fun u _ => hterm u)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_prod, ZMod.card_units_eq_totient, Nat.cast_mul]
  rw [unitFourierCoeff, norm_div, Complex.norm_natCast]
  have hden : (0 : ℝ) < (m.totient * c.totient : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.totient_pos.mpr (NeZero.pos m))
      (Nat.totient_pos.mpr (NeZero.pos c)))
  exact (div_le_one hden).mpr hnum

/-- The original profile and signed coefficient retain the Gauss gain.
The comparison uses q>=cK^2/g and a nonpositive exponent. -/
theorem centralCoefficient_bound {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c g m : ℕ) [NeZero c] [NeZero g] [NeZero m],
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
        (e : ℕ) (K : ℝ), 0 < K → ∀ (neg : Bool) (ε : ℤ),
      ∀ x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g),
        0 < x.1 → g ∣ c * x.1 ^ 2 → RawDyadic.positiveProfile ((x.1 : ℝ) / K) ≠ 0 →
      ‖centralCoefficient G ξ ψ e K neg ε x‖ ≤ C * ((c : ℝ) * K ^ 2 / (g : ℝ)) ^ (-1 / 2 + δ) := by
  obtain ⟨C, hC, hGauss⟩ := dirichlet_gauss_weight_subpolynomial hδ
  refine ⟨C, hC, ?_⟩
  intro c g m _ _ _ G hG ξ ψ e K hK neg ε x hx hdiv hprofile
  have hcR : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr (NeZero.pos g)
  have hQ : 0 < c * x.1 ^ 2 := Nat.mul_pos (NeZero.pos c) (pow_pos hx 2)
  have hq : 0 < c * x.1 ^ 2 / g := Nat.div_pos (Nat.le_of_dvd hQ hdiv) (NeZero.pos g)
  letI : NeZero (c * x.1 ^ 2 / g) := ⟨hq.ne'⟩
  let k : ℤ := if neg then -(x.1 : ℤ) else (x.1 : ℤ)
  have hsmall {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hp : ‖(RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (RawDyadic.positiveProfile_nonneg _)]
    exact RawDyadic.positiveProfile_le_one _
  have hweight : ‖(RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ) *
      ((unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g * e) k)
        (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m)) *
        RawMellin.signedCharacterWeight x.2 (cubeDivisorRoot g ^ 3 / g) e ε)‖ ≤ 1 :=
    hsmall hp (hsmall (hsmall (fourier_norm_le_one G hG _ _ ξ ψ) (ξ.norm_le_one _))
      (RawMellin.signedCharacterWeight_norm_le _ _ _ _))
  have hcoeff : ‖centralCoefficient G ξ ψ e K neg ε x‖ ≤
      ‖gaussSum x.2 ZMod.stdAddChar‖ / (c * x.1 ^ 2 / g).totient := by
    rw [centralCoefficient, dif_pos hq]
    dsimp only
    rw [RawMellin.originalCharacterCoeff_signed_factorization]
    have heq : (RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ) *
        ((unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g * e) k)
          (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m)) *
          (RawMellin.signedCharacterWeight x.2 (cubeDivisorRoot g ^ 3 / g) e ε *
            (gaussSum x.2 ZMod.stdAddChar / ((c * x.1 ^ 2 / g).totient : ℂ)))) =
        ((RawDyadic.positiveProfile ((x.1 : ℝ) / K) : ℂ) *
          ((unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g * e) k)
            (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m)) *
            RawMellin.signedCharacterWeight x.2 (cubeDivisorRoot g ^ 3 / g) e ε)) *
          (gaussSum x.2 ZMod.stdAddChar / ((c * x.1 ^ 2 / g).totient : ℂ)) := by ring
    rw [heq, norm_mul]
    simpa only [one_mul, norm_div, Complex.norm_natCast] using
      mul_le_mul_of_nonneg_right hweight (norm_nonneg (gaussSum x.2 ZMod.stdAddChar /
        ((c * x.1 ^ 2 / g).totient : ℂ)))
  have hbase : (c : ℝ) * K ^ 2 / (g : ℝ) ≤ ((c * x.1 ^ 2 / g : ℕ) : ℝ) := by
    have hn : K < (x.1 : ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ hK).mp (RawDyadic.positiveProfile_support hprofile).1
    apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos g))).mpr
    have heq : ((c * x.1 ^ 2 / g : ℕ) : ℝ) * (g : ℝ) = (c : ℝ) * (x.1 : ℝ) ^ 2 := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hn.le 2) (Nat.cast_nonneg c)
  exact hcoeff.trans ((hGauss _ x.2).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)) hC.le))

theorem centralIntegrand_stronglyMeasurable {c g m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (e : ℕ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) :
    StronglyMeasurable (centralIntegrand G ξ ψ e w X Y H P K neg ε b R S) := by
  unfold centralIntegrand
  apply Finset.stronglyMeasurable_fun_sum S
  intro x _
  have hk := (RawDyadic.actualMellinKernel_stronglyMeasurable w X Y ((x.1 : ℝ) / K)
    (ε : ℝ) (if neg then -1 else 1) (H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) P
    (rawSignedPhaseDenominator (c * x.1 ^ 2) (cubeDivisorRoot g * e) ε) (1 / 2) (1 / 2)).comp_measurable
    (continuous_snd.prodMk (continuous_fst.sub (continuous_snd.div_const 3))).measurable
  have hL : Continuous (fun z : ℝ × ℝ => criticalL ξ x z.2) :=
    (criticalL_continuous ξ x).comp continuous_snd
  have hD : Continuous (fun z : ℝ × ℝ => transversePolynomial neg ψ b R z.1 x z.2) := by
    unfold transversePolynomial
    apply (originalPolynomial_continuous neg ψ b R x).comp
    fun_prop
  have hcst : StronglyMeasurable (fun _z : ℝ × ℝ => centralCoefficient G ξ ψ e K neg ε x) :=
    stronglyMeasurable_const
  convert ((hcst.mul hk).mul hL.stronglyMeasurable).mul hD.stronglyMeasurable using 1 <;>
    ext z <;> simp only [centralTerm, Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- The complete actual central double integral at fixed g,e,xi,psi.
The bound has the original external P^(-3/2) normalization. Both
longitudinal tails and the full transverse integral are included. -/
theorem central_integral_bound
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
        (∀ x ∈ S, RawDyadic.positiveProfile ((x.1 : ℝ) / K) ≠ 0) →
        (∀ x ∈ S, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      let R₀ := 1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)
      let T₀ := longitudinalConstant * R₀
      let F := centralIntegrand G ξ ψ e w X Y H P K neg ε b R S
      Integrable F (volume.prod volume) ∧
      ‖((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        (∫ z : ℝ × ℝ, F z ∂(volume.prod volume))‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          P ^ (-(3 / 2 : ℝ)) * Real.sqrt ((H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) * P) /
          Real.sqrt R₀ * ((c : ℝ) * K ^ 2 / (g : ℝ)) ^ (-1 / 2 + δ) *
          Real.sqrt (K * ((16 * (c : ℝ) * K ^ 2 / (g : ℝ) * T₀) ^ (1 + δ))) *
          Real.sqrt (((c * g : ℕ) : ℝ) ^ δ * ((c : ℝ) ^ 2 * K ^ 4 * T₀ + P)) * A := by
  obtain ⟨C_G, hC_G, hcoeff⟩ := centralCoefficient_bound hδ hδmax
  obtain ⟨U, C_K, hC_K, hkernel⟩ := actual_kernel_weighted_bound B
  obtain ⟨C_P, hC_P, hproduct⟩ := product_weighted_bound hMS hLS hδ (by linarith)
  refine ⟨U, 10 * C_G * C_K * C_P / (2 * Real.pi) ^ 2, by positivity, ?_⟩
  intro X Y hX hY w H P K hH hP hK c c₁ g e m _ _ _ hc hc₁ hcop hsf hc8 he hm
    G hG ξ ψ neg ε hε S hpos hdiv hprofile hgauss R hR b A hA hb
  subst m
  dsimp only
  let R₀ := 1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)
  let T₀ := longitudinalConstant * R₀
  have hRone : 1 ≤ R₀ := by
    have hh : 0 ≤ H ^ 3 / ((c : ℝ) * P * K ^ 2) := by positivity
    dsimp only [R₀]
    linarith
  have hRpos : 0 < R₀ := zero_lt_one.trans_le hRone
  have hT0 : 1 ≤ T₀ := hRone.trans (le_mul_of_one_le_left hRpos.le longitudinalConstant_one_le)
  have hTpos : 0 < T₀ := zero_lt_one.trans_le hT0
  have hep : 0 < c / c.gcd (cubeDivisorRoot g) := raw_periodic_reduced_period_pos c (cubeDivisorRoot g)
  have hepos : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hep.ne' he)
  have hD : 0 < cubeDivisorRoot g * e := Nat.mul_pos (cubeDivisorRoot_pos g) hepos
  have hsize (x) (hx : x ∈ S) : (x.1 : ℝ) ≤ 4 * K :=
    ((div_lt_iff₀ hK).mp (RawDyadic.positiveProfile_support (hprofile x hx)).2).le
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M_K := (C_K * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
    Real.sqrt ((H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) * P) / Real.sqrt R₀
  let M_G := C_G * ((c : ℝ) * K ^ 2 / (g : ℝ)) ^ (-1 / 2 + δ)
  let M_P := C_P * Real.sqrt (K * ((16 * (c : ℝ) * K ^ 2 / (g : ℝ) * T₀) ^ (1 + δ))) *
    Real.sqrt (((c * g : ℕ) : ℝ) ^ δ * ((c : ℝ) ^ 2 * K ^ 4 * T₀ + P)) * A
  have hMK : 0 ≤ M_K := by dsimp only [M_K]; positivity
  have hMG : 0 ≤ M_G := by dsimp only [M_G]; positivity
  have hMP : 0 ≤ M_P := by dsimp only [M_P]; positivity
  let W : ℝ × ℝ → ℝ := fun z =>
    ((1 + |z.2 / T₀|) ^ (-3 : ℝ) * productSum ξ ψ neg b R S z.1 z.2) *
      RawMellin.transverseWeight z.1
  have hW0 (z : ℝ × ℝ) : 0 ≤ W z := by
    dsimp only [W]
    exact mul_nonneg (mul_nonneg (by positivity) (productSum_nonneg ξ ψ neg b R S _ _))
      (RawMellin.transverseWeight_nonneg _)
  have hW : Continuous W := by
    have hprod : Continuous (fun z : ℝ × ℝ => productSum ξ ψ neg b R S z.1 z.2) := by
      apply continuous_finsetSum
      intro x _
      apply ((criticalL_continuous ξ x).comp continuous_snd).norm.mul
      apply Continuous.norm
      unfold transversePolynomial
      apply (originalPolynomial_continuous neg ψ b R x).comp
      fun_prop
    have hwgt : Continuous (fun z : ℝ × ℝ => (1 + |z.2 / T₀|) ^ (-3 : ℝ)) :=
      (continuous_const.add (continuous_snd.div_const T₀).abs).rpow_const
        (fun z => Or.inl (ne_of_gt (by positivity : 0 < 1 + |z.2 / T₀|)))
    exact (hwgt.mul hprod).mul (RawMellin.continuous_transverseWeight.comp continuous_fst)
  have hprod (u : ℝ) := hproduct c c₁ g e hc hc₁ hcop hsf hc8 he ξ ψ neg S hpos hdiv hgauss
    K P T₀ hK hP hT0 hsize R hR b A hA hb u
  have hrow (u : ℝ) : Integrable (fun t : ℝ => W (u, t)) :=
    (hprod u).1.mul_const (RawMellin.transverseWeight u)
  have hrowBound (u : ℝ) : (∫ t : ℝ, ‖W (u, t)‖) ≤ M_P * RawMellin.transverseWeight u := by
    have hn (t : ℝ) : ‖W (u, t)‖ = W (u, t) := Real.norm_of_nonneg (hW0 (u, t))
    simp_rw [hn]
    change (∫ t : ℝ, ((1 + |t / T₀|) ^ (-3 : ℝ) * productSum ξ ψ neg b R S u t) *
      RawMellin.transverseWeight u) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hprod u).2 (RawMellin.transverseWeight_nonneg _)
  have hnormMeas : AEStronglyMeasurable (fun u : ℝ => ∫ t : ℝ, ‖W (u, t)‖) :=
    hW.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have hnormInt : Integrable (fun u : ℝ => ∫ t : ℝ, ‖W (u, t)‖) :=
    (RawMellin.transverseWeight_integrable_and_bound.1.const_mul M_P).mono' hnormMeas
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hrowBound u))
  have hWInt : Integrable W (volume.prod volume) :=
    (integrable_prod_iff hW.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hrow, hnormInt⟩
  have hWtotal : (∫ z : ℝ × ℝ, W z ∂(volume.prod volume)) ≤ 10 * M_P := by
    rw [integral_prod _ hWInt]
    have hrowBound' (u : ℝ) : (∫ t : ℝ, W (u, t)) ≤ M_P * RawMellin.transverseWeight u := by
      calc
        _ = ∫ t : ℝ, ‖W (u, t)‖ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg (hW0 (u, t))).symm)
        _ ≤ _ := hrowBound u
    calc
      _ ≤ ∫ u : ℝ, M_P * RawMellin.transverseWeight u :=
        integral_mono hWInt.integral_prod_left
          (RawMellin.transverseWeight_integrable_and_bound.1.const_mul M_P) hrowBound'
      _ = M_P * ∫ u : ℝ, RawMellin.transverseWeight u := integral_const_mul _ _
      _ ≤ M_P * 10 := mul_le_mul_of_nonneg_left RawMellin.transverseWeight_integrable_and_bound.2 hMP
      _ = _ := by ring
  let F := centralIntegrand G ξ ψ e w X Y H P K neg ε b R S
  have hpoint (z : ℝ × ℝ) : ‖F z‖ ≤ (M_G * M_K) * W z := by
    have hterm (x) (hx : x ∈ S) :
        ‖centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2‖ ≤
          (M_G * M_K) * ((1 + |z.2 / T₀|) ^ (-3 : ℝ) *
            (‖criticalL ξ x z.2‖ * ‖transversePolynomial neg ψ b R z.1 x z.2‖)) *
            RawMellin.transverseWeight z.1 := by
      let k : ℤ := if neg then -(x.1 : ℤ) else (x.1 : ℤ)
      have hkabs : k.natAbs = x.1 := by cases neg <;> simp [k]
      have hkreal : |(k : ℝ)| = (x.1 : ℝ) := by
        cases neg <;> simp [k, abs_of_nonneg (Nat.cast_nonneg x.1 : (0 : ℝ) ≤ _)]
      have hkp : RawDyadic.positiveProfile (|(k : ℝ)| / K) ≠ 0 := by simpa only [hkreal] using hprofile x hx
      have hsign : (if neg then (-1 : ℝ) else 1) = 1 ∨ (if neg then (-1 : ℝ) else 1) = -1 := by
        cases neg <;> simp
      have hh := hkernel X Y (if neg then -1 else 1) hX hY hsign w H P K hH hP hK
        c (cubeDivisorRoot g * e) (NeZero.pos c) hD k hkp ε hε z.2 (z.1 - z.2 / 3)
      dsimp only at hh
      rw [hkabs, hkreal, show z.2 / 3 + (z.1 - z.2 / 3) = z.1 by ring] at hh
      have hcc := hcoeff c g _ G hG ξ ψ e K hK neg ε x (hpos x hx) (hdiv x hx) (hprofile x hx)
      dsimp only [centralTerm]
      rw [norm_mul, norm_mul, norm_mul]
      have ht := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hcc hh (norm_nonneg _) (by positivity))
          (norm_nonneg (criticalL ξ x z.2))) (norm_nonneg (transversePolynomial neg ψ b R z.1 x z.2))
      convert ht using 1 <;> dsimp only [M_G, M_K, RawMellin.transverseWeight, R₀, T₀] <;> ring
    calc
      _ ≤ ∑ x ∈ S, ‖centralTerm G ξ ψ e w X Y H P K neg ε b R x z.1 z.2‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ S, (M_G * M_K) * ((1 + |z.2 / T₀|) ^ (-3 : ℝ) *
          (‖criticalL ξ x z.2‖ * ‖transversePolynomial neg ψ b R z.1 x z.2‖)) *
          RawMellin.transverseWeight z.1 := Finset.sum_le_sum hterm
      _ = _ := by
        dsimp only [W, productSum]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hmajor := hWInt.const_mul (M_G * M_K)
  have hFI : Integrable F (volume.prod volume) := hmajor.mono'
    (centralIntegrand_stronglyMeasurable G ξ ψ e w X Y H P K neg ε b R S).aestronglyMeasurable
    (Filter.Eventually.of_forall hpoint)
  have hFbound : ‖∫ z : ℝ × ℝ, F z ∂(volume.prod volume)‖ ≤ (M_G * M_K) * (10 * M_P) := by
    calc
      _ ≤ ∫ z : ℝ × ℝ, (M_G * M_K) * W z ∂(volume.prod volume) :=
        norm_integral_le_of_norm_le hmajor (Filter.Eventually.of_forall hpoint)
      _ = (M_G * M_K) * ∫ z : ℝ × ℝ, W z ∂(volume.prod volume) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hWtotal (mul_nonneg hMG hMK)
  refine ⟨hFI, ?_⟩
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2)]
  have hh := mul_le_mul_of_nonneg_left hFbound
    (show 0 ≤ P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 by positivity)
  convert hh using 1 <;> dsimp only [M_G, M_K, M_P, R₀, T₀] <;> ring

#print axioms centralCoefficient
#print axioms centralTerm
#print axioms centralIntegrand
#print axioms centralCoefficient_bound
#print axioms centralIntegrand_stronglyMeasurable
#print axioms central_integral_bound

end EllipticFirstMoment.RawJoint
