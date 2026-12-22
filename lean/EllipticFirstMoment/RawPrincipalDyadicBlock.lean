import EllipticFirstMoment.RawPrincipalFourierWeight
import EllipticFirstMoment.RawPrincipalFiniteSums
import EllipticFirstMoment.RawDyadicAmplitudeDerivatives

set_option autoImplicit false

/-!
# The expanded actual principal dyadic block

The finite block retains both gcd filters on the original signed h,
the exact original Fourier coefficient, the rational cubic phase,
the original Jacobi factor at c*k, and the variable character factors.
Its amplitude is the previously
defined dyadic amplitude, and the positive k profile remains outside
the character and h,r sums. The r sum retains the actual condition
Coprime(r,c|k|^2), which varies with k inside the block.

The estimate uses the zeroth derivative bound, finite absolute sums and
the proved arithmetic Fourier-weight total. No Young input, arbitrary
amplitude bound, coefficient L1 bound or principal-block estimate is an
external hypothesis. The original divisor bound constant is retained
linearly, including its zero case.

This file estimates the explicitly expanded finite block. Equality with
the pointwise principal projection of the original h,k,r sum, including
dependent finite-sum reindexing, remains a separate theorem. It is not
assumed here. Final substitutions for X,Y and the infinite dyadic sum
also remain separate. This new source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter Set
open scoped BigOperators Classical SchwartzMap

/-- The actual squarefree Gauss normalization, extended by zero at r=0. -/
noncomputable def rawPrincipalNormalizedCoefficient (b : ℕ → ℂ) (r : ℕ) : ℂ :=
  if hr : r = 0 then 0 else by
    letI : NeZero r := ⟨hr⟩
    exact b r * ((ArithmeticFunction.moebius r : ℂ) *
      gaussSum (jacobiChar r) ZMod.stdAddChar / (Real.sqrt r : ℂ))

theorem rawPrincipalNormalizedCoefficient_norm (b : ℕ → ℂ) {r : ℕ}
    (hr : 0 < r) (hsf : Squarefree r) (h6 : r.Coprime 6) :
    ‖rawPrincipalNormalizedCoefficient b r‖ = ‖b r‖ := by
  letI : NeZero r := ⟨hr.ne'⟩
  rw [rawPrincipalNormalizedCoefficient, dif_neg hr.ne']
  exact raw_normalized_gauss_coefficient_norm r hsf h6 (b r)

/-- The phase exp(-2πi h³/(c r k²)), before any absolute-value estimate. -/
noncomputable def rawPrincipalCubicPhase (c : ℕ) (h k : ℤ) (r : ℕ) : ℂ :=
  Complex.exp
    (((-2 * Real.pi * (h : ℝ) ^ 3 /
      ((c : ℝ) * (r : ℝ) * (k : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I)

theorem rawPrincipalCubicPhase_norm (c : ℕ) (h k : ℤ) (r : ℕ) :
    ‖rawPrincipalCubicPhase c h k r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The original Poisson Jacobi factor at the signed product c*k,
extended by zero at r=0. Coprimality does not replace its value by one. -/
noncomputable def rawPrincipalJacobiFactor (c : ℕ) (k : ℤ) (r : ℕ) : ℂ :=
  if hr : r = 0 then 0 else by
    letI : NeZero r := ⟨hr⟩
    exact jacobiChar r ((c : ZMod r) * (k : ZMod r))

theorem rawPrincipalJacobiFactor_eq (c : ℕ) (k : ℤ) (r : ℕ) [NeZero r] :
    rawPrincipalJacobiFactor c k r = jacobiChar r ((c : ZMod r) * (k : ZMod r)) := by
  rw [rawPrincipalJacobiFactor, dif_neg (NeZero.ne r)]

theorem rawPrincipalJacobiFactor_norm_le (c : ℕ) (k : ℤ) (r : ℕ) :
    ‖rawPrincipalJacobiFactor c k r‖ ≤ 1 := by
  by_cases hr : r = 0
  · simp only [rawPrincipalJacobiFactor, dif_pos hr, norm_zero, zero_le_one]
  · letI : NeZero r := ⟨hr⟩
    rw [rawPrincipalJacobiFactor_eq]
    rcases jacobiChar_isQuadratic r ((c : ZMod r) * (k : ZMod r)) with h | h | h
    · rw [h, norm_zero]
      norm_num
    · simpa only [h, norm_one] using (le_rfl : (1 : ℝ) ≤ 1)
    · simpa only [h, norm_neg, norm_one] using (le_rfl : (1 : ℝ) ≤ 1)

/-- The signed variable is z=h/(d₀e); no absolute value is applied to
the character arguments. The four Mellin character values and the
original Jacobi factor are all retained. -/
noncomputable def rawPrincipalOscillation {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (d e : ℕ) (h k : ℤ) (r : ℕ) : ℂ :=
  let z : ℤ := h / ((cubeDivisorRoot d * e : ℕ) : ℤ)
  rawPrincipalCubicPhase c h k r *
    ((star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m)) *
    (χ (r : ZMod q) * ψ (r : ZMod c)) * rawPrincipalJacobiFactor c k r

theorem rawPrincipalOscillation_norm_le {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (d e : ℕ) (h k : ℤ) (r : ℕ) :
    ‖rawPrincipalOscillation χ ξ ψ d e h k r‖ ≤ 1 := by
  let z : ℤ := h / ((cubeDivisorRoot d * e : ℕ) : ℤ)
  have hz : ‖(star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_star]
    calc
      _ ≤ (1 : ℝ) * 1 :=
        mul_le_mul (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _))
          (ξ.norm_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hr : ‖χ (r : ZMod q) * ψ (r : ZMod c)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (χ.norm_le_one _) (ψ.norm_le_one _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hbase : ‖rawPrincipalCubicPhase c h k r *
      ((star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m)) *
      (χ (r : ZMod q) * ψ (r : ZMod c))‖ ≤ 1 := by
    rw [norm_mul, norm_mul, rawPrincipalCubicPhase_norm, one_mul]
    exact (mul_le_mul hz hr (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change ‖rawPrincipalCubicPhase c h k r *
    ((star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m)) *
    (χ (r : ZMod q) * ψ (r : ZMod c)) * rawPrincipalJacobiFactor c k r‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul hbase (rawPrincipalJacobiFactor_norm_le c k r)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Both gcd conditions are imposed on the original signed frequency. -/
def rawPrincipalHBranch (S : Finset ℤ) (Q c d e : ℕ) : Finset ℤ :=
  S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d ∧
    Int.gcd (h / (cubeDivisorRoot d : ℤ))
      ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e)

/-- The actual h,r sum in one character term, with its P^(-3/2)
normalization, sharp finite r set and required coprimality with Q. -/
noncomputable def rawPrincipalCharacterSum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (Q d e : ℕ) (k : ℤ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
    ∑ h ∈ rawPrincipalHBranch S Q c d e, ∑ r ∈ R.filter (fun r => r.Coprime Q),
      rawPrincipalNormalizedCoefficient b r *
        (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
          rawPrincipalOscillation χ ξ ψ d e h k r)

/-- The principal χ fiber is taken for each ξ, with the coefficient
rawOriginalCharacterCoeff appearing without replacement. -/
noncomputable def rawPrincipalExpandedBranch
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors) (e : ℕ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
    ∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
      rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
        (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
      rawPrincipalCharacterSum w X Y κ εH εK H P χ ξ ψ
        (c * n ^ 2) g.val e k S R b

noncomputable def rawPrincipalExpandedGcd
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  exact ∑ e : p.divisors, by
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    exact rawPrincipalExpandedBranch (m := p / e.val)
      w X Y κ εH εK H P G k g e.val S R b

noncomputable def rawPrincipalExpandedFrequency
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    exact ∑ g : (c * k.natAbs ^ 2).divisors,
      rawPrincipalExpandedGcd w X Y κ εH εK H P G k g S R b

/-- The outside positive profile is the original k cutoff. The h cutoff
is already part of the actual normalized amplitude. -/
noncomputable def rawPrincipalDyadicBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawPrincipalExpandedFrequency w X Y (|(k : ℝ)| / K) εH εK H P G k S R b

/-- Homogeneity of the proved finite sum estimate retains C_b explicitly.
This auxiliary statement is used only with the actual amplitude and
character factors below. -/
theorem raw_principal_finite_absolute_sum_with_constant (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H P M C_b : ℝ),
      0 ≤ H → 0 < P → 0 ≤ M → 0 ≤ C_b →
      ∀ (L : ℕ), 0 < L → ∀ (S : Finset ℤ) (R : Finset ℕ),
      (∀ h ∈ S, h ≠ 0 ∧ |(h : ℝ)| ≤ 4 * H ∧ (L : ℤ) ∣ h) →
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ (b : ℕ → ℂ), (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      ∀ F : ℤ → ℕ → ℂ, (∀ h ∈ S, ∀ r ∈ R, ‖F h r‖ ≤ M) →
      ‖((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ∑ h ∈ S, ∑ r ∈ R, b r * F h r‖ ≤
        C * C_b * M * (H / (L : ℝ)) * P ^ (-(1 / 2 : ℝ) + η) := by
  obtain ⟨C, hC, hfinite⟩ := raw_principal_finite_absolute_sum D hη
  refine ⟨C, hC, ?_⟩
  intro H P M C_b hH hP hM hC_b L hL S R hS hR b hb F hF
  by_cases hzero : C_b = 0
  · subst C_b
    have hbzero (r : ℕ) (hr : r ∈ R) : b r = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hb r hr) (norm_nonneg _))
    have hz : (∑ h ∈ S, ∑ r ∈ R, b r * F h r) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      exact Finset.sum_eq_zero (fun r hr => by rw [hbzero r hr, zero_mul])
    simp only [hz, mul_zero, norm_zero, zero_mul, le_refl]
  · have hpos : 0 < C_b := lt_of_le_of_ne hC_b (Ne.symm hzero)
    let a : ℕ → ℂ := fun r => b r / (C_b : ℂ)
    have ha (r : ℕ) (hr : r ∈ R) : ‖a r‖ ≤ (r.divisors.card : ℝ) ^ D := by
      dsimp only [a]
      rw [norm_div, Complex.norm_of_nonneg hC_b]
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hb r hr)
    have hcoeff (r : ℕ) : (C_b : ℂ) * a r = b r := by
      dsimp only [a]
      field_simp [Complex.ofReal_ne_zero.mpr hzero] <;> ring
    have hinner : (∑ h ∈ S, ∑ r ∈ R, b r * F h r) =
        (C_b : ℂ) * ∑ h ∈ S, ∑ r ∈ R, a r * F h r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← mul_assoc, hcoeff]
    have hsum : (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑ h ∈ S, ∑ r ∈ R, b r * F h r) =
        (C_b : ℂ) * (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑ h ∈ S, ∑ r ∈ R, a r * F h r) := by
      rw [hinner]
      ring
    have hbase := hfinite H P M hH hP hM L hL S R hS hR a ha F hF
    calc
      _ = C_b * ‖((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑ h ∈ S, ∑ r ∈ R, a r * F h r‖ := by
        rw [hsum, norm_mul, Complex.norm_of_nonneg hC_b]
      _ ≤ C_b * (C * M * (H / (L : ℝ)) * P ^ (-(1 / 2 : ℝ) + η)) :=
        mul_le_mul_of_nonneg_left hbase hC_b
      _ = _ := by ring

/-- Before summing the arithmetic weights, the original outside k
profile is retained. The finite seminorm family and positive constant
are uniform in all scales, finite sets, periods and actual coefficients. -/
theorem rawPrincipalDyadicBlock_profile_weight_bound (D J : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εH εK H P K : ℝ,
        0 ≤ X → 0 ≤ Y → (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
        0 < H → 0 < P → 0 < K →
      ∀ (w : 𝓢(ℝ × ℝ, ℂ)) (c : ℕ) [NeZero c]
        (G : ZMod c → ZMod c → ℂ) (S T : Finset ℤ) (R : Finset ℕ),
        (∀ h ∈ S, h ≠ 0 ∧ |(h : ℝ)| ≤ 4 * H ∧ (h : ℝ) = εH * |(h : ℝ)|) →
        (∀ k ∈ T, k ≠ 0 ∧ |(k : ℝ)| / K ∈ Icc (1 : ℝ) 4 ∧
          (k : ℝ) = εK * |(k : ℝ)|) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
        ‖rawPrincipalDyadicBlock w X Y εH εK H P K G S T R b‖ ≤
          (C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J * H * P ^ (-(1 / 2 : ℝ) + η)) *
            ∑ k ∈ T, RawDyadic.positiveProfile (|(k : ℝ)| / K) *
              rawPrincipalFourierWeight G k := by
  obtain ⟨U, A, hA, hamp⟩ := RawDyadic.amplitude_derivatives_decay 0 J
  obtain ⟨F, hF, hfinite⟩ := raw_principal_finite_absolute_sum_with_constant D hη
  refine ⟨U, F * A, mul_pos hF hA, ?_⟩
  intro X Y εH εK H P K hX hY hεH hεK hH hP hK w c _ G S T R hS hT hR C_b hC_b b hb
  let M : ℝ := A * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ J
  let B : ℝ := F * C_b * M * H * P ^ (-(1 / 2 : ℝ) + η)
  have hseminorm : 0 ≤ (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    apply_nonneg _ _
  have hden : 0 < 1 + X + Y := by positivity
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hA.le hseminorm) (pow_pos hden J).le
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRdyadic (r : ℕ) (hr : r ∈ R) : P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P :=
    ⟨(hR r hr).1, (hR r hr).2.1⟩
  have hbnorm (r : ℕ) (hr : r ∈ R) :
      ‖rawPrincipalNormalizedCoefficient b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D := by
    have hrpos : 0 < r := Nat.cast_pos.mp (hP.trans (hR r hr).1)
    rw [rawPrincipalNormalizedCoefficient_norm b hrpos (hR r hr).2.2.1 (hR r hr).2.2.2]
    exact hb r hr
  have hamplitude (κ : ℝ) (hκ : κ ∈ Icc (1 : ℝ) 4) (z : ℝ × ℝ) :
      ‖RawDyadic.amplitude w X Y κ εH εK z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using
      hamp X Y κ εH εK hX hY hκ hεH hεK w 0 (Nat.zero_le 0) z
  have hcharacter {q m : ℕ} [NeZero q] [NeZero m]
      (κ : ℝ) (hκ : κ ∈ Icc (1 : ℝ) 4)
      (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
      (ψ : DirichletCharacter ℂ c) (Q d e : ℕ) (hd : 0 < d) (he : 0 < e) (k : ℤ) :
      ‖rawPrincipalCharacterSum w X Y κ εH εK H P χ ξ ψ Q d e k S R b‖ ≤
        B / ((cubeDivisorRoot d : ℝ) * (e : ℝ)) := by
    have hbranch (h : ℤ) (hh : h ∈ rawPrincipalHBranch S Q c d e) :
        h ≠ 0 ∧ |(h : ℝ)| ≤ 4 * H ∧ ((cubeDivisorRoot d * e : ℕ) : ℤ) ∣ h := by
      obtain ⟨hhS, hgcd, hebranch⟩ := Finset.mem_filter.mp hh
      exact ⟨(hS h hhS).1, (hS h hhS).2.1,
        raw_two_gcd_branch_divisible hd h hgcd hebranch⟩
    have hosc (h : ℤ) (_hh : h ∈ rawPrincipalHBranch S Q c d e) (r : ℕ)
        (_hr : r ∈ R.filter (fun r => r.Coprime Q)) :
        ‖RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
          rawPrincipalOscillation χ ξ ψ d e h k r‖ ≤ M := by
      rw [norm_mul]
      calc
        _ ≤ M * 1 := mul_le_mul (hamplitude κ hκ _)
          (rawPrincipalOscillation_norm_le χ ξ ψ d e h k r) (norm_nonneg _) hM
        _ = M := mul_one M
    calc
      _ ≤ F * C_b * M * (H / ((cubeDivisorRoot d * e : ℕ) : ℝ)) *
          P ^ (-(1 / 2 : ℝ) + η) :=
        hfinite H P M C_b hH.le hP hM hC_b (cubeDivisorRoot d * e)
          (Nat.mul_pos (cubeDivisorRoot_pos d) he) (rawPrincipalHBranch S Q c d e)
          (R.filter (fun r => r.Coprime Q)) hbranch
          (fun r hr => hRdyadic r (Finset.mem_filter.mp hr).1)
          (rawPrincipalNormalizedCoefficient b)
          (fun r hr => hbnorm r (Finset.mem_filter.mp hr).1)
          (fun h r => RawDyadic.amplitude w X Y κ εH εK
            (|(h : ℝ)| / H, (r : ℝ) / P) *
            rawPrincipalOscillation χ ξ ψ d e h k r) hosc
      _ = _ := by dsimp only [B]; rw [Nat.cast_mul]; ring
  have hbranch {n m : ℕ} [NeZero n] [NeZero m]
      (κ : ℝ) (hκ : κ ∈ Icc (1 : ℝ) 4) (k : ℤ)
      (g : (c * n ^ 2).divisors) (e : ℕ) (he : 0 < e) :
      ‖rawPrincipalExpandedBranch (m := m) w X Y κ εH εK H P G k g e S R b‖ ≤
        B * rawPrincipalFourierBranchWeight (m := m) G k g e := by
    letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
    unfold rawPrincipalExpandedBranch rawPrincipalFourierBranchWeight
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ξ _ => ?_))
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _ => ?_))
    rw [norm_mul]
    calc
      _ ≤ ‖rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
          (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ‖ *
          (B / ((cubeDivisorRoot g.val : ℝ) * (e : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hcharacter κ hκ χ ξ ψ (c * n ^ 2) g.val e
            (Nat.pos_of_mem_divisors g.property) he k) (norm_nonneg _)
      _ = _ := by ring
  have hgcd {n : ℕ} [NeZero n] (κ : ℝ) (hκ : κ ∈ Icc (1 : ℝ) 4)
      (k : ℤ) (g : (c * n ^ 2).divisors) :
      ‖rawPrincipalExpandedGcd w X Y κ εH εK H P G k g S R b‖ ≤
        B * rawPrincipalFourierGcdWeight G k g := by
    let p := c / c.gcd (cubeDivisorRoot g.val)
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    unfold rawPrincipalExpandedGcd rawPrincipalFourierGcdWeight
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ => ?_))
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    exact hbranch κ hκ k g e.val (Nat.pos_of_mem_divisors e.property)
  have hfrequency (κ : ℝ) (hκ : κ ∈ Icc (1 : ℝ) 4) (k : ℤ) (hk : k ≠ 0) :
      ‖rawPrincipalExpandedFrequency w X Y κ εH εK H P G k S R b‖ ≤
        B * rawPrincipalFourierWeight G k := by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    simp only [rawPrincipalExpandedFrequency, rawPrincipalFourierWeight, dif_neg hk]
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => hgcd κ hκ k g))
  have hpoint (k : ℤ) (hk : k ∈ T) :
      ‖(RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
        rawPrincipalExpandedFrequency w X Y (|(k : ℝ)| / K) εH εK H P G k S R b‖ ≤
        B * (RawDyadic.positiveProfile (|(k : ℝ)| / K) *
          rawPrincipalFourierWeight G k) := by
    rw [norm_mul, Complex.norm_of_nonneg (RawDyadic.positiveProfile_nonneg _)]
    calc
      _ ≤ RawDyadic.positiveProfile (|(k : ℝ)| / K) *
          (B * rawPrincipalFourierWeight G k) :=
        mul_le_mul_of_nonneg_left (hfrequency _ (hT k hk).2.1 k (hT k hk).1)
          (RawDyadic.positiveProfile_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ T, B * (RawDyadic.positiveProfile (|(k : ℝ)| / K) *
        rawPrincipalFourierWeight G k) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hpoint)
    _ = B * ∑ k ∈ T, RawDyadic.positiveProfile (|(k : ℝ)| / K) *
        rawPrincipalFourierWeight G k := by rw [Finset.mul_sum]
    _ = _ := by dsimp only [B, M]; ring

/-- The expanded actual principal block has the stated c^(-1/2),
H P^(-1/2+η) and (cK)^η factors. No analytic mean-value input is used. -/
theorem rawPrincipalDyadicBlock_bound (D J : ℕ) {η : ℝ} (hη : 0 < η)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εH εK H P K : ℝ,
        0 ≤ X → 0 ≤ Y → (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
        0 < H → 0 < P → 0 < K →
      ∀ (w : 𝓢(ℝ × ℝ, ℂ)) (c c1 : ℕ) [NeZero c], c = c0 * c1 → Squarefree c1 →
      ∀ (G : ZMod c → ZMod c → ℂ), (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ (S T : Finset ℤ) (R : Finset ℕ),
        (∀ h ∈ S, h ≠ 0 ∧ |(h : ℝ)| ≤ 4 * H ∧ (h : ℝ) = εH * |(h : ℝ)|) →
        (∀ k ∈ T, k ≠ 0 ∧ |(k : ℝ)| / K ∈ Icc (1 : ℝ) 4 ∧
          (k : ℝ) = εK * |(k : ℝ)|) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
        ‖rawPrincipalDyadicBlock w X Y εH εK H P K G S T R b‖ ≤
          (C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * (c : ℝ) ^ (-(1 / 2 : ℝ)) *
            H * P ^ (-(1 / 2 : ℝ) + η) * ((c : ℝ) * K) ^ η := by
  obtain ⟨U, A, hA, hprofile⟩ := rawPrincipalDyadicBlock_profile_weight_bound D J hη
  obtain ⟨W, hW, hweight⟩ := rawPrincipalFourierWeight_epsilon_upper_sum hη c0 hc0
  refine ⟨U, A * W, mul_pos hA hW, ?_⟩
  intro X Y εH εK H P K hX hY hεH hεK hH hP hK w c c1 _ hc hc1
    G hG S T R hS hT hR C_b hC_b b hb
  let B : ℝ := A * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
    (1 + X + Y) ^ J * H * P ^ (-(1 / 2 : ℝ) + η)
  have hseminorm : 0 ≤ (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    apply_nonneg _ _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hweightT (k : ℤ) (hk : k ∈ T) : k ≠ 0 ∧ (k.natAbs : ℝ) ≤ 4 * K := by
    refine ⟨(hT k hk).1, ?_⟩
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (div_le_iff₀ hK).mp (hT k hk).2.1.2
  have hsum : (∑ k ∈ T, RawDyadic.positiveProfile (|(k : ℝ)| / K) *
      rawPrincipalFourierWeight G k) ≤
      W * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η := by
    calc
      _ ≤ ∑ k ∈ T, rawPrincipalFourierWeight G k := Finset.sum_le_sum (fun k _ => by
        exact (mul_le_mul_of_nonneg_right (RawDyadic.positiveProfile_le_one _)
          (rawPrincipalFourierWeight_nonneg G k)).trans_eq (one_mul _))
      _ ≤ _ := hweight c c1 hc hc1 G hG K hK T hweightT
  calc
    _ ≤ B * ∑ k ∈ T, RawDyadic.positiveProfile (|(k : ℝ)| / K) *
        rawPrincipalFourierWeight G k :=
      hprofile X Y εH εK H P K hX hY hεH hεK hH hP hK w c G S T R hS hT hR C_b hC_b b hb
    _ ≤ B * (W * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η) :=
      mul_le_mul_of_nonneg_left hsum hB
    _ = _ := by dsimp only [B]; ring

#print axioms rawPrincipalNormalizedCoefficient
#print axioms rawPrincipalNormalizedCoefficient_norm
#print axioms rawPrincipalCubicPhase
#print axioms rawPrincipalCubicPhase_norm
#print axioms rawPrincipalJacobiFactor
#print axioms rawPrincipalJacobiFactor_eq
#print axioms rawPrincipalJacobiFactor_norm_le
#print axioms rawPrincipalOscillation
#print axioms rawPrincipalOscillation_norm_le
#print axioms rawPrincipalHBranch
#print axioms rawPrincipalCharacterSum
#print axioms rawPrincipalExpandedBranch
#print axioms rawPrincipalExpandedGcd
#print axioms rawPrincipalExpandedFrequency
#print axioms rawPrincipalDyadicBlock
#print axioms raw_principal_finite_absolute_sum_with_constant
#print axioms rawPrincipalDyadicBlock_profile_weight_bound
#print axioms rawPrincipalDyadicBlock_bound

end EllipticFirstMoment

