import EllipticFirstMoment.RawJointCentralIdentity
import EllipticFirstMoment.RawNonprincipalMellinBound

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# All central characters in the original large-g branch

The older lattice bound treated the nonprincipal characters. The
large-g central term also contains the principal character after
its residue has been separated. This file therefore applies the
already proved weighted central-integral estimate to all characters.
The original inverse Fourier coefficients and the scale H/(g0*e)
are retained. No nonprincipal restriction or residue estimate is used.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open MeasureTheory DirichletCharacter Set
open scoped BigOperators Classical SchwartzMap

/-- Exact finite assembly of the original central components. The
singleton integrability premise is supplied by the already proved
weighted-integral theorem in the exported branch bound below. -/
theorem rawCentralComponent_sum_eq_weighted_integral
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (G : ZMod c → ZMod c → ℂ) (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q g e : ℕ) (k ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ) (s : Finset (DirichletCharacter ℂ q))
    (hi : ∀ χ ∈ s, Integrable
      (RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
        (H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) P
        (rawSignedPhaseDenominator Q (cubeDivisorRoot g * e) ε)
        (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
        (RawMellin.commonCoefficient b k ψ) {χ}
        (changeLevel (Nat.dvd_lcm_right q m) ξ)
        (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε))
      (volume.prod volume)) :
    (∑ χ ∈ s, rawPrincipalSignedCharacterComponent false w X Y κ εK H P G χ ξ ψ Q g e k ε R b) =
      ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g * e) k)
          (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m)) *
        (∫ z : ℝ × ℝ,
          RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
            (H / ((cubeDivisorRoot g * e : ℕ) : ℝ)) P
            (rawSignedPhaseDenominator Q (cubeDivisorRoot g * e) ε)
            (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
            (RawMellin.commonCoefficient b k ψ) s (changeLevel (Nat.dvd_lcm_right q m) ξ)
            (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε) z
          ∂(volume.prod volume)) := by
  let D := cubeDivisorRoot g * e
  let a : DirichletCharacter ℂ q → ℂ := fun χ =>
    RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε *
      (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))
  let f : DirichletCharacter ℂ q → ℝ × ℝ → ℂ := fun χ z =>
    a χ * rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b z.2 z.1
  have hfi (χ : DirichletCharacter ℂ q) (hχ : χ ∈ s) : Integrable (f χ) (volume.prod volume) := by
    have heq : f χ = RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
        (RawMellin.commonCoefficient b k ψ) {χ} (changeLevel (Nat.dvd_lcm_right q m) ξ)
        (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε) := by
      funext z
      simpa only [Finset.sum_singleton] using
        rawSignedCharacterMellinRow_weighted_eq_actual w X Y κ εK H P ξ ψ Q D k ε R b {χ}
          (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε) z.1 z.2
    rw [heq]
    exact hi χ hχ
  have hint (χ : DirichletCharacter ℂ q) (hχ : χ ∈ s) :
      a χ * (∫ t₂ : ℝ, ∫ t₁ : ℝ,
        rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁) =
      ∫ z : ℝ × ℝ, f χ z ∂(volume.prod volume) := by
    rw [integral_prod_symm (f χ) (hfi χ hχ)]
    simp only [f, integral_const_mul]
  let W : ℂ := ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
    (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m))
  calc
    _ = ∑ χ ∈ s, W * (∫ z : ℝ × ℝ, f χ z ∂(volume.prod volume)) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [← hint χ hχ]
      simp only [rawPrincipalSignedCharacterComponent, Bool.coe_false, if_false,
        RawMellin.originalCharacterCoeff_signed_factorization, W, a, D]
      ring
    _ = W * (∫ z : ℝ × ℝ, ∑ χ ∈ s, f χ z ∂(volume.prod volume)) := by
      rw [integral_finsetSum s hfi, Finset.mul_sum]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z =>
        rawSignedCharacterMellinRow_weighted_eq_actual w X Y κ εK H P ξ ψ Q D k ε R b s
          (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g ^ 3 / g) e ε) z.1 z.2)

/-- One literal original g,e central branch, including all characters. -/
noncomputable def rawAllCentralSignedBranch
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  letI : NeZero (c * k.natAbs ^ 2) := ⟨(Nat.mem_divisors.mp g.property).2⟩
  let q := c * k.natAbs ^ 2 / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, ∑ χ : DirichletCharacter ℂ q,
    rawPrincipalSignedCharacterComponent false w X Y κ εK H P G χ ξ ψ (c * k.natAbs ^ 2)
      g.val e.val k ε R b

/-- The complete original central branch retains the g0*e scale.
The compact Mellin theorem is proved internally; only the cited
Dirichlet mean square is an external analytic input. -/
theorem rawAllCentralSignedBranch_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower B : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P : ℝ, 0 < H → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ (k : ℤ) [NeZero k.natAbs], k ≠ 0 →
      ∀ g : (c * k.natAbs ^ 2).divisors,
      ∀ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      let D := cubeDivisorRoot g.val * e.val
      let q := c * k.natAbs ^ 2 / g.val
      ‖rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b‖ ≤
        P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
          (((1 / (2 * Real.pi)) ^ 2 : ℝ) *
            ((C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ B) * Real.sqrt ((H / (D : ℝ)) * P) *
              (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) *
              Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ)) := by
  obtain ⟨S, C, hC, hvertical⟩ := RawDyadic.actualMellinKernel_weighted_vertical_bound_with_constant
    youngCubicMellinKernelInput_proved hMS c₀ hc₀ divisorPower B hδ hδ₁
  refine ⟨S, C, hC, ?_⟩
  intro X Y κ εK hX hY hκ hεK w H P hH hP c c₁ _ hc hc₁ hcop hsf
    k _ hk g e ε hε R hR C_b hC_b b hb G hG
  let Q := c * k.natAbs ^ 2
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  let D := cubeDivisorRoot g.val * e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  have hQ : 0 < Q := Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)
  have hD : 0 < D := Nat.mul_pos (cubeDivisorRoot_pos g.val) (Nat.pos_of_mem_divisors e.property)
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hℓ : q.lcm m ≤ c₀ * q := true_mellin_modulus_le hc hc₀ hc₁ hcop hsf
    (Int.natAbs_pos.mpr hk) (Nat.dvd_of_mem_divisors g.property) (Nat.dvd_of_mem_divisors e.property)
  have hεreal : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> norm_num
  let V := (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
    Real.sqrt ((H / (D : ℝ)) * P) *
    (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) *
    Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ
  have hV : 0 ≤ V := by
    have hsem := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [V]
    positivity
  let F (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
      (s : Finset (DirichletCharacter ℂ q)) : ℝ × ℝ → ℂ :=
    RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
      (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
      (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
      (RawMellin.commonCoefficient b k ψ) s (changeLevel (Nat.dvd_lcm_right q m) ξ)
      (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g.val ^ 3 / g.val) e.val ε)
  have hF (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
      (s : Finset (DirichletCharacter ℂ q)) :
      Integrable (F ξ ψ s) (volume.prod volume) ∧
        ‖∫ z : ℝ × ℝ, F ξ ψ s z ∂(volume.prod volume)‖ ≤ V := by
    have hcoeff (r : ℕ) (hr : r ∈ R.filter (fun r => r.Coprime Q)) :
        ‖RawMellin.commonCoefficient b k ψ r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower := by
      have hrR := (Finset.mem_filter.mp hr).1
      exact RawMellin.commonCoefficient_divisor_bound b k ψ
        (Nat.cast_pos.mp (hPpos.trans (hR r hrR).1))
        (hR r hrR).2.2.1 (hR r hrR).2.2.2 C_b divisorPower (hb r hrR)
    have hh := hvertical X Y κ (ε : ℝ) εK hX hY hκ hεreal hεK w
      (H / (D : ℝ)) P (div_pos hH (Nat.cast_pos.mpr hD)) hPpos
      (rawSignedPhaseDenominator Q D ε) (rawSignedPhaseDenominator_ne_zero hQ hD hε)
      q (q.lcm m) (Nat.dvd_lcm_left q m) hℓ P hP (R.filter (fun r => r.Coprime Q))
      (fun r hr => ⟨(hR r (Finset.mem_filter.mp hr).1).1, (hR r (Finset.mem_filter.mp hr).1).2.1⟩)
      C_b hC_b (RawMellin.commonCoefficient b k ψ) hcoeff s
      (changeLevel (Nat.dvd_lcm_right q m) ξ)
      (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g.val ^ 3 / g.val) e.val ε)
      (fun χ _ => RawMellin.originalSignedCharacterWeight_norm_le χ g.val e.val ε)
    have hratio := rawSignedPhaseDenominator_original_ratio (NeZero.pos c) hD k hk hε H P hPpos.ne'
    exact ⟨hh.1, by simpa only [V, Q, hratio] using hh.2⟩
  let A (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) : ℝ :=
    ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹)‖
  have hA : (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, A ξ ψ) ≤
      Real.sqrt (c.gcd k.natAbs) := by
    have hi := (unitFourierCoeff_inverse_l1 (signedSampledPeriodicFourier (m := m) G D k)).trans_le
      (signed_periodic_character_coeff_l1_le (q := c) (m := m) G hG
        (cubeDivisorRoot g.val) e.val k (Nat.dvd_of_mem_divisors e.property) rfl)
    simpa only [A, Fintype.sum_prod_type, Prod.inv_mk] using hi
  have hterm (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) :
      ‖∑ χ : DirichletCharacter ℂ q,
        rawPrincipalSignedCharacterComponent false w X Y κ εK H P G χ ξ ψ Q g.val e.val k ε R b‖ ≤
      (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2) * A ξ ψ * V := by
    rw [rawCentralComponent_sum_eq_weighted_integral w X Y κ εK H P G ξ ψ Q g.val e.val k ε R b
      Finset.univ (fun χ _ => (hF ξ ψ {χ}).1)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hpref : 0 ≤ P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 := by positivity
    have hcoeff :
        ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹)‖ *
          ‖ξ (ε : ZMod m)‖ ≤ A ξ ψ := by
      simpa only [A, mul_one] using mul_le_mul_of_nonneg_left
        (ξ.norm_le_one (ε : ZMod m))
        (norm_nonneg (unitFourierCoeff
          (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹)))
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hpref)
      (hF ξ ψ Finset.univ).2 (norm_nonneg _) (mul_nonneg hpref (norm_nonneg _))
    convert hh using 1 <;> ring
  change ‖rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b‖ ≤ _
  unfold rawAllCentralSignedBranch
  calc
    _ ≤ ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2) * A ξ ψ * V := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ξ _ => ?_))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => hterm ξ ψ))
    _ = (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2) *
        (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, A ξ ψ) * V := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2) * Real.sqrt (c.gcd k.natAbs) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) hV
    _ = _ := by dsimp only [V]; ring

#print axioms rawCentralComponent_sum_eq_weighted_integral
#print axioms rawAllCentralSignedBranch
#print axioms rawAllCentralSignedBranch_bound

end EllipticFirstMoment
