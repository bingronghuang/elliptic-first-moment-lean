import EllipticFirstMoment.RawNonprincipalMellinIntegrability
import EllipticFirstMoment.RawWeightedMellinScaling
import EllipticFirstMoment.TrueLModulus

set_option autoImplicit false

/-!
# The actual nonprincipal signed branch from its central Mellin integral

The original finite lattice sum is identified with the product integral
only after joint integrability has been proved. The original common
coefficient, r,Q filter, signed character weight and Gauss factor are kept.
The true lcm modulus is bounded using c = c₀ c₁ with coprime factors and
squarefree c₁. The outer inverse-index Fourier coefficients are summed
with their proved L1 bound, without paying for the Gauss weights twice.

The uniform constant is chosen before c₁, k, the divisor branches, all
characters, the coefficient constant and the Schwartz function. This
module retains the explicit compact-kernel and classical mean-square
inputs. The subsequent d,e,k sums and dyadic scale sums are not asserted.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

/-- Pointwise identification, before either integration or estimation. -/
theorem rawSignedCharacterMellinRow_weighted_eq_actual
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (k ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ)
    (s : Finset (DirichletCharacter ℂ q))
    (weight : DirichletCharacter ℂ q → ℂ) (t₁ t₂ : ℝ) :
    (∑ χ ∈ s, (weight χ * (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁) =
      RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
        (RawMellin.commonCoefficient b k ψ) s
        (changeLevel (Nat.dvd_lcm_right q m) ξ) weight (t₁, t₂) := by
  simp only [RawDyadic.weightedActualMellinIntegrand, RawDyadic.actualMellinKernel,
    rawSignedCharacterMellinRow, dirichletCriticalL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  ring

/-- Fubini uses the joint integrability of the same actual integrand.
The finite-character interchanges themselves were proved separately. -/
theorem rawSignedCharacterLatticeSum_complete_eq_product_integral
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (d e : ℕ) (R : Finset ℕ) (b : ℕ → ℂ)
    (hInt : Integrable
      (RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
        (RawMellin.commonCoefficient b k ψ) (rawNonprincipalMellinCharacters q m ξ)
        (changeLevel (Nat.dvd_lcm_right q m) ξ)
        (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε))
      (volume.prod volume)) :
    (∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
      (RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b) =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ z : ℝ × ℝ,
          RawDyadic.weightedActualMellinIntegrand w X Y κ (ε : ℝ) εK
            (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
            (Nat.dvd_lcm_left q m) (R.filter (fun r => r.Coprime Q))
            (RawMellin.commonCoefficient b k ψ) (rawNonprincipalMellinCharacters q m ξ)
            (changeLevel (Nat.dvd_lcm_right q m) ξ)
            (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε) z
          ∂(volume.prod volume))) := by
  rw [rawSignedCharacterLatticeSum_complete_original_weight_eq_mellin
    hYoung w X Y κ εK hH hP ξ ψ Q D hQ hD k hε d e R b]
  simp_rw [rawSignedCharacterMellinRow_weighted_eq_actual]
  rw [← (RawMellin.central_integral_bridge hInt).2.2.2]

/-- A complete original g,e branch, including the ξ,ψ Fourier sums.
Only the explicitly cited analytic inputs remain. In particular neither
the lcm bound, a block estimate, integrability nor a Fourier bound is an
input. The displayed power of P is still the original normalization. -/
theorem rawNonprincipalSignedBranch_complete_bound
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P : ℝ, 0 < H → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ (k : ℤ) [NeZero k.natAbs], k ≠ 0 →
      ∀ g : (c * k.natAbs ^ 2).divisors,
      ∀ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      let D := cubeDivisorRoot g.val * e.val
      let q := c * k.natAbs ^ 2 / g.val
      ‖rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e
          (rawSignedCompleteSupport H ε) R b‖ ≤
        P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
          (((1 / (2 * Real.pi)) ^ 2 : ℝ) *
            ((C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ J) * Real.sqrt ((H / (D : ℝ)) * P) *
              (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) *
              Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ)) := by
  obtain ⟨S, C, hC, hvertical⟩ :=
    RawDyadic.actualMellinKernel_weighted_vertical_bound_with_constant
      hYoung hMS c₀ hc₀ divisorPower J hδ hδ₁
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
  have hD : 0 < D := Nat.mul_pos (cubeDivisorRoot_pos g.val)
    (Nat.pos_of_mem_divisors e.property)
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hℓ : q.lcm m ≤ c₀ * q :=
    true_mellin_modulus_le hc hc₀ hc₁ hcop hsf (Int.natAbs_pos.mpr hk)
      (Nat.dvd_of_mem_divisors g.property) (Nat.dvd_of_mem_divisors e.property)
  have hεreal : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> norm_num
  let B : ℝ :=
    ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
      ((C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
        (1 + X + Y) ^ J) * Real.sqrt ((H / (D : ℝ)) * P) *
        (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) *
        Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have hw := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    positivity
  let T (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) : ℂ :=
    ∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
      (RawMellin.signedCharacterWeight χ (cubeDivisorRoot g.val ^ 3 / g.val) e.val ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b
  have hT (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) : ‖T ξ ψ‖ ≤ B := by
    have hcoeff (r : ℕ) (hr : r ∈ R.filter (fun r => r.Coprime Q)) :
        ‖RawMellin.commonCoefficient b k ψ r‖ ≤
          C_b * (r.divisors.card : ℝ) ^ divisorPower := by
      have hrR := (Finset.mem_filter.mp hr).1
      have hrpos : 0 < r := Nat.cast_pos.mp (hPpos.trans (hR r hrR).1)
      exact RawMellin.commonCoefficient_divisor_bound b k ψ hrpos
        (hR r hrR).2.2.1 (hR r hrR).2.2.2 C_b divisorPower (hb r hrR)
    obtain ⟨hInt, hBound⟩ :=
      hvertical X Y κ (ε : ℝ) εK hX hY hκ hεreal hεK w
        (H / (D : ℝ)) P (div_pos hH (Nat.cast_pos.mpr hD)) hPpos
        (rawSignedPhaseDenominator Q D ε) (rawSignedPhaseDenominator_ne_zero hQ hD hε)
        q (q.lcm m) (Nat.dvd_lcm_left q m) hℓ P hP
        (R.filter (fun r => r.Coprime Q))
        (fun r hr => ⟨(hR r (Finset.mem_filter.mp hr).1).1,
          (hR r (Finset.mem_filter.mp hr).1).2.1⟩)
        C_b hC_b (RawMellin.commonCoefficient b k ψ) hcoeff
        (rawNonprincipalMellinCharacters q m ξ)
        (changeLevel (Nat.dvd_lcm_right q m) ξ)
        (fun χ => RawMellin.signedCharacterWeight χ (cubeDivisorRoot g.val ^ 3 / g.val) e.val ε)
        (fun χ _ => RawMellin.originalSignedCharacterWeight_norm_le χ g.val e.val ε)
    change ‖∑ χ ∈ rawNonprincipalMellinCharacters q m ξ, _‖ ≤ B
    rw [rawSignedCharacterLatticeSum_complete_eq_product_integral
      hYoung w X Y κ εK hH hPpos ξ ψ Q D hQ hD k hε g.val e.val R b hInt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hratio := rawSignedPhaseDenominator_original_ratio
      (NeZero.pos c) hD k hk hε H P hPpos.ne'
    change _ ≤ B
    dsimp only [B]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [Q, hratio] using hBound
  let A (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) : ℝ :=
    ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k) (ξ⁻¹, ψ⁻¹)‖
  have hA : (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, A ξ ψ) ≤
      Real.sqrt (c.gcd k.natAbs) := by
    have hb' := signed_periodic_character_coeff_l1_le (q := c) (m := m)
      G hG (cubeDivisorRoot g.val) e.val k (Nat.dvd_of_mem_divisors e.property) rfl
    have hi := (unitFourierCoeff_inverse_l1
      (signedSampledPeriodicFourier (m := m) G D k)).trans_le hb'
    simpa only [A, Fintype.sum_prod_type, Prod.inv_mk] using hi
  have hterm (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) :
      ‖(((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k)
          (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m))) * T ξ ψ‖ ≤
        P ^ (-(3 / 2 : ℝ)) * A ξ ψ * B := by
    rw [norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg hPpos.le _)]
    calc
      _ ≤ (P ^ (-(3 / 2 : ℝ)) * (A ξ ψ * 1)) * B :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ξ.norm_le_one _) (norm_nonneg _))
            (Real.rpow_nonneg hPpos.le _))
          (hT ξ ψ) (norm_nonneg _) (by dsimp [A]; positivity)
      _ = _ := by ring
  change ‖rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e
      (rawSignedCompleteSupport H ε) R b‖ ≤
    P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) * B
  unfold rawNonprincipalSignedBranch
  calc
    _ ≤ ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        P ^ (-(3 / 2 : ℝ)) * A ξ ψ * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ξ _ => ?_))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => hterm ξ ψ))
    _ = P ^ (-(3 / 2 : ℝ)) *
        (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, A ξ ψ) * B := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hPpos.le _)) hB

#print axioms rawSignedCharacterMellinRow_weighted_eq_actual
#print axioms rawSignedCharacterLatticeSum_complete_eq_product_integral
#print axioms rawNonprincipalSignedBranch_complete_bound

end EllipticFirstMoment
