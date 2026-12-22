import EllipticFirstMoment.RawNonprincipalMellinBound
import EllipticFirstMoment.PeriodicGcdSum

set_option autoImplicit false

/-!
# The genuine nonprincipal divisor weights and their frequency total

The nested divisor family is exactly g | c n² and e | c/gcd(c,d₀),
where d₀ is the divisibility cube root of g. Its real weight retains
q = c n²/g and 1/sqrt(d₀e). Positive divisor membership proves d₀e ≥ 1;
divisibility proves the period's divisor count is at most that of c.
No estimate for these sums is an input.

The original signed-frequency sum is bounded using its actual analytic
branch theorem. The separate signed k-weight estimate uses |k| ≤ 4K,
as required by the support of the actual positive dyadic profile. It is
valid for every K > 0, including K < 1. The powers η and δ and the factor
16 are displayed; their later epsilon absorption is not asserted here.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

noncomputable def rawNonprincipalDivisorWeight (c n : ℕ) (P δ : ℝ)
    (g : (c * n ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) : ℝ :=
  Real.sqrt (((c * n ^ 2 / g.val : ℕ) : ℝ) + P) *
    ((c * n ^ 2 / g.val : ℕ) : ℝ) ^ (2 * δ) /
      Real.sqrt ((cubeDivisorRoot g.val * e.val : ℕ) : ℝ)

noncomputable def rawNonprincipalDivisorTotal (c n : ℕ) (P δ : ℝ) : ℝ :=
  ∑ g : (c * n ^ 2).divisors,
    ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      rawNonprincipalDivisorWeight c n P δ g e

theorem rawNonprincipalDivisorWeight_nonneg (c n : ℕ) (P δ : ℝ)
    (g : (c * n ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) :
    0 ≤ rawNonprincipalDivisorWeight c n P δ g e := by
  unfold rawNonprincipalDivisorWeight
  exact div_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.sqrt_nonneg _)

theorem rawNonprincipalDivisorTotal_nonneg (c n : ℕ) (P δ : ℝ) :
    0 ≤ rawNonprincipalDivisorTotal c n P δ := by
  exact Finset.sum_nonneg (fun g _ => Finset.sum_nonneg
    (fun e _ => rawNonprincipalDivisorWeight_nonneg c n P δ g e))

/-- Both q ≤ c n² and d₀e ≥ 1 follow from the genuine branch data. -/
theorem rawNonprincipalDivisorWeight_le (c n : ℕ) (P : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (g : (c * n ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) :
    rawNonprincipalDivisorWeight c n P δ g e ≤
      Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
        ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ) := by
  have hq : ((c * n ^ 2 / g.val : ℕ) : ℝ) ≤ (c * n ^ 2 : ℕ) := by
    exact_mod_cast Nat.div_le_self (c * n ^ 2) g.val
  have hD : (1 : ℝ) ≤ (cubeDivisorRoot g.val * e.val : ℕ) := by
    exact_mod_cast (show 1 ≤ cubeDivisorRoot g.val * e.val from
      Nat.mul_pos (cubeDivisorRoot_pos g.val) (Nat.pos_of_mem_divisors e.property))
  unfold rawNonprincipalDivisorWeight
  calc
    _ ≤ Real.sqrt (((c * n ^ 2 / g.val : ℕ) : ℝ) + P) *
        ((c * n ^ 2 / g.val : ℕ) : ℝ) ^ (2 * δ) :=
      div_le_self
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.one_le_sqrt.mpr hD)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (add_le_add hq (le_refl P)))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)

/-- The e-family costs at most τ(c), not its period or the number c.
The g-family costs exactly τ(c n²) before the small-power estimate. -/
theorem rawNonprincipalDivisorTotal_card_bound {c n : ℕ} (hc : 0 < c)
    (P : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    rawNonprincipalDivisorTotal c n P δ ≤
      ((c * n ^ 2).divisors.card : ℝ) * (c.divisors.card : ℝ) *
        (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
          ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) := by
  let B := Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
    ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hecard (g : (c * n ^ 2).divisors) :
      ((c / c.gcd (cubeDivisorRoot g.val)).divisors.card : ℝ) ≤ c.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne'
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c (cubeDivisorRoot g.val))))
  change (∑ g : (c * n ^ 2).divisors,
    ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      rawNonprincipalDivisorWeight c n P δ g e) ≤
    ((c * n ^ 2).divisors.card : ℝ) * (c.divisors.card : ℝ) * B
  calc
    _ ≤ ∑ _g : (c * n ^ 2).divisors, (c.divisors.card : ℝ) * B := by
      apply Finset.sum_le_sum
      intro g _
      calc
        _ ≤ ∑ _e : (c / c.gcd (cubeDivisorRoot g.val)).divisors, B :=
          Finset.sum_le_sum (fun e _ => rawNonprincipalDivisorWeight_le c n P hδ g e)
        _ = ((c / c.gcd (cubeDivisorRoot g.val)).divisors.card : ℝ) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hecard g) hB
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- Constants depend on η alone; δ ≥ 0 is still quantified afterward. -/
theorem rawNonprincipalDivisorTotal_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ c n : ℕ, 0 < c → 0 < n →
      ∀ P δ : ℝ, 0 ≤ δ →
      rawNonprincipalDivisorTotal c n P δ ≤
        C * (c : ℝ) ^ η * ((c * n ^ 2 : ℕ) : ℝ) ^ (η + 2 * δ) *
          Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨C * C, mul_pos hC hC, ?_⟩
  intro c n hc hn P δ hδ
  have hQ : 0 < c * n ^ 2 := Nat.mul_pos hc (pow_pos hn 2)
  have hQR : (0 : ℝ) < (c * n ^ 2 : ℕ) := Nat.cast_pos.mpr hQ
  calc
    _ ≤ ((c * n ^ 2).divisors.card : ℝ) * (c.divisors.card : ℝ) *
        (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
          ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) :=
      rawNonprincipalDivisorTotal_card_bound hc P hδ
    _ ≤ (C * ((c * n ^ 2 : ℕ) : ℝ) ^ η) * (C * (c : ℝ) ^ η) *
        (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
          ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hdiv (c * n ^ 2) hQ) (hdiv c hc)
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hQR]
      ring

/-- The original signed k range can be any finite subset of |k| ≤ 4K.
No lower bound on K is imposed. The proof uses the genuine signed gcd
sum and keeps its period cost explicit. -/
theorem rawNonprincipalDivisorTotal_frequency_sum {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c →
      ∀ K P δ : ℝ, 0 < K → 0 ≤ δ →
      ∀ T : Finset ℤ, (∀ k ∈ T, k ≠ 0) →
        (∀ k ∈ T, |(k : ℝ)| ≤ 4 * K) →
      (∑ k ∈ T, Real.sqrt (c.gcd k.natAbs) *
        rawNonprincipalDivisorTotal c k.natAbs P δ) ≤
        C * K * (c : ℝ) ^ (2 * η) *
          (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) := by
  obtain ⟨C_D, hC_D, hD⟩ := rawNonprincipalDivisorTotal_small_power hη
  obtain ⟨C_G, hC_G, hG⟩ := periodic_fourier_gcd_frequency_sum hη
  refine ⟨2 * C_D * C_G, by positivity, ?_⟩
  intro c hc K P δ hK hδ T hzero hbox
  let M := C_D * (c : ℝ) ^ η *
    (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
      Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have htotal (k : ℤ) (hk : k ∈ T) :
      rawNonprincipalDivisorTotal c k.natAbs P δ ≤ M := by
    have hkN : 0 < k.natAbs := Int.natAbs_pos.mpr (hzero k hk)
    have hn : (k.natAbs : ℝ) ≤ 4 * K := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hbox k hk
    have hQ : ((c * k.natAbs ^ 2 : ℕ) : ℝ) ≤ 16 * (c : ℝ) * K ^ 2 := by
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg k.natAbs) hn 2
      have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg c)
      push_cast
      nlinarith
    calc
      _ ≤ C_D * (c : ℝ) ^ η * ((c * k.natAbs ^ 2 : ℕ) : ℝ) ^ (η + 2 * δ) *
          Real.sqrt (((c * k.natAbs ^ 2 : ℕ) : ℝ) + P) := hD c k.natAbs hc hkN P δ hδ
      _ ≤ M := mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by positivity)) (by positivity))
        (Real.sqrt_le_sqrt (add_le_add hQ (le_refl P))) (Real.sqrt_nonneg _) (by positivity)
  have hgcd : (∑ k ∈ T, Real.sqrt (c.gcd k.natAbs)) ≤ C_G * (2 * K) * (c : ℝ) ^ η := by
    simpa only [Nat.gcd_comm] using
      hG c hc (2 * K) (by positivity) T hzero (fun k hk => by
        have hh := hbox k hk
        linarith)
  calc
    _ ≤ ∑ k ∈ T, Real.sqrt (c.gcd k.natAbs) * M :=
      Finset.sum_le_sum (fun k hk =>
        mul_le_mul_of_nonneg_left (htotal k hk) (Real.sqrt_nonneg _))
    _ = (∑ k ∈ T, Real.sqrt (c.gcd k.natAbs)) * M := by rw [Finset.sum_mul]
    _ ≤ (C_G * (2 * K) * (c : ℝ) ^ η) * M :=
      mul_le_mul_of_nonneg_right hgcd hM
    _ = _ := by
      dsimp only [M]
      have he : (c : ℝ) ^ (2 * η) = (c : ℝ) ^ η * (c : ℝ) ^ η := by
        rw [show 2 * η = η + η by ring, Real.rpow_add (Nat.cast_pos.mpr hc)]
      rw [he]
      ring

/-- Exact normalization, including the original d₀e scale. -/
theorem rawNonprincipal_sqrt_scale {H P : ℝ} (hH : 0 ≤ H) (hP : 0 ≤ P) (D : ℕ) :
    Real.sqrt ((H / (D : ℝ)) * P) = Real.sqrt (H * P) / Real.sqrt (D : ℝ) := by
  rw [show (H / (D : ℝ)) * P = (H * P) / (D : ℝ) by ring,
    Real.sqrt_div (mul_nonneg hH hP)]

/-- All genuine g,e branches of one original signed frequency are summed.
The actual periodic G and its inverse-index Fourier coefficients remain
inside the branch theorem; no estimate for an arbitrary family is assumed. -/
theorem rawNonprincipalSignedFrequency_complete_divisor_bound
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P : ℝ, 0 < H → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ k : ℤ, k ≠ 0 → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ‖rawNonprincipalSignedFrequency w X Y κ εK H P G k ε
          (rawSignedCompleteSupport H ε) R b‖ ≤
        (P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
          ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * Real.sqrt (H * P) *
          (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ) *
          rawNonprincipalDivisorTotal c k.natAbs P δ := by
  obtain ⟨S, C, hC, hbranch⟩ := rawNonprincipalSignedBranch_complete_bound
    hYoung hMS c₀ hc₀ divisorPower J hδ hδ₁
  refine ⟨S, C, hC, ?_⟩
  intro X Y κ εK hX hY hκ hεK w H P hH hP c c₁ _ hc hc₁ hcop hsf
    k hk ε hε R hR C_b hC_b b hb G hG
  letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let A := P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
    ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
    (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ J) * Real.sqrt (H * P) *
    (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ
  have hterm (g : (c * k.natAbs ^ 2).divisors)
      (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) :
      ‖rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e
        (rawSignedCompleteSupport H ε) R b‖ ≤
        A * rawNonprincipalDivisorWeight c k.natAbs P δ g e := by
    have hh := hbranch X Y κ εK hX hY hκ hεK w H P hH hP
      c c₁ hc hc₁ hcop hsf k hk g e ε hε R hR C_b hC_b b hb G hG
    dsimp only at hh
    refine hh.trans_eq ?_
    rw [rawNonprincipal_sqrt_scale hH.le hPpos.le]
    dsimp only [A, rawNonprincipalDivisorWeight]
    ring
  change ‖rawNonprincipalSignedFrequency w X Y κ εK H P G k ε
    (rawSignedCompleteSupport H ε) R b‖ ≤ A * rawNonprincipalDivisorTotal c k.natAbs P δ
  rw [rawNonprincipalSignedFrequency, dif_neg hk]
  calc
    _ ≤ ∑ g : (c * k.natAbs ^ 2).divisors,
        ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
          A * rawNonprincipalDivisorWeight c k.natAbs P δ g e := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ => hterm g e))
    _ = _ := by simp only [rawNonprincipalDivisorTotal, Finset.mul_sum]

/-- The normalization is exactly sqrt(H)/P, with no small-power loss. -/
theorem rawNonprincipal_original_normalization {H P : ℝ} (hH : 0 ≤ H) (hP : 0 < P) :
    P ^ (-(3 / 2 : ℝ)) * Real.sqrt (H * P) = Real.sqrt H / P := by
  have hpow : P ^ (-(3 / 2 : ℝ)) * Real.sqrt P = P⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP]
    norm_num [Real.rpow_neg_one]
  rw [Real.sqrt_mul hH]
  calc
    _ = Real.sqrt H * (P ^ (-(3 / 2 : ℝ)) * Real.sqrt P) := by ring
    _ = _ := by rw [hpow, div_eq_mul_inv]

/-- The original finite block with complete signed h support and its
actual k profile. The profile itself proves K < |k| < 4K on contributing
terms. Constants precede the finite sets, G, b and all scales. This bound
does not absorb η,δ into a renamed epsilon or sum the H,K dyadic scales. -/
theorem rawNonprincipalPointwiseBlock_complete_bound
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 1 ≤ P → 0 < K →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ T : Finset ℤ, ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ‖rawNonprincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G
          (rawSignedCompleteSupport H ε) T R b‖ ≤
        ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * (Real.sqrt H / P) *
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
          K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) := by
  obtain ⟨S, C_V, hC_V, hfreq⟩ := rawNonprincipalSignedFrequency_complete_divisor_bound
    hYoung hMS c₀ hc₀ divisorPower J hδ hδ₁
  obtain ⟨C_D, hC_D, hweight⟩ := rawNonprincipalDivisorTotal_frequency_sum hη
  refine ⟨S, C_V * C_D, mul_pos hC_V hC_D, ?_⟩
  intro X Y εK hX hY hεK w H P K hH hP hK c c₁ _ hc hc₁ hcop hsf
    ε hε T R hR C_b hC_b b hb G hG
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  let T₀ : Finset ℤ := T.filter (fun k : ℤ => RawDyadic.positiveProfile (|(k : ℝ)| / K) ≠ 0)
  have hband (k : ℤ) (hk : k ∈ T₀) :
      K < (k.natAbs : ℝ) ∧ (k.natAbs : ℝ) < 4 * K := by
    have hs := RawDyadic.positiveProfile_support (Finset.mem_filter.mp hk).2
    have hl := (lt_div_iff₀ hK).mp hs.1
    have hu := (div_lt_iff₀ hK).mp hs.2
    constructor
    · simpa only [one_mul, Nat.cast_natAbs, Int.cast_abs] using hl
    · simpa only [Nat.cast_natAbs, Int.cast_abs] using hu
  have hzero (k : ℤ) (hk : k ∈ T₀) : k ≠ 0 := by
    intro h
    subst k
    have hz := (hband 0 hk).1
    norm_num at hz
    linarith
  have hbox (k : ℤ) (hk : k ∈ T₀) : |(k : ℝ)| ≤ 4 * K := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (hband k hk).2.le
  let F (k : ℤ) : ℂ :=
    (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
      rawNonprincipalSignedFrequency w X Y (|(k : ℝ)| / K) εK H P G k ε
        (rawSignedCompleteSupport H ε) R b
  let A₀ : ℝ := P ^ (-(3 / 2 : ℝ)) * ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
    (C_V * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ J) * Real.sqrt (H * P) * P ^ δ
  let A : ℝ := A₀ * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ)
  have hA₀ : 0 ≤ A₀ := by
    dsimp only [A₀]
    have hw := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hF (k : ℤ) (hk : k ∈ T₀) :
      ‖F k‖ ≤ A * (Real.sqrt (c.gcd k.natAbs) *
        rawNonprincipalDivisorTotal c k.natAbs P δ) := by
    have hs := RawDyadic.positiveProfile_support (Finset.mem_filter.mp hk).2
    have hκ : |(k : ℝ)| / K ∈ Icc (1 : ℝ) 4 := ⟨hs.1.le, hs.2.le⟩
    have hphase :
        (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) ≤
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_left (pow_nonneg hH.le 3) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hK.le (hband k hk).1.le 2) (mul_nonneg hcR.le hPpos.le)
    have hB := hfreq X Y (|(k : ℝ)| / K) εK hX hY hκ hεK w H P hH hP
      c c₁ hc hc₁ hcop hsf k (hzero k hk) ε hε R hR C_b hC_b b hb G hG
    calc
      _ ≤ ‖rawNonprincipalSignedFrequency w X Y (|(k : ℝ)| / K) εK H P G k ε
          (rawSignedCompleteSupport H ε) R b‖ := by
        dsimp only [F]
        rw [norm_mul, Complex.norm_of_nonneg (RawDyadic.positiveProfile_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (RawDyadic.positiveProfile_le_one _)
      _ ≤ _ := hB.trans (by
        calc
          _ = (A₀ *
              (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ)) *
              (Real.sqrt (c.gcd k.natAbs) * rawNonprincipalDivisorTotal c k.natAbs P δ) := by
            dsimp only [A₀]
            ring
          _ ≤ A * (Real.sqrt (c.gcd k.natAbs) *
              rawNonprincipalDivisorTotal c k.natAbs P δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphase hA₀)
              (mul_nonneg (Real.sqrt_nonneg _)
                (rawNonprincipalDivisorTotal_nonneg c k.natAbs P δ)))
  have hfilter : (∑ k ∈ T, F k) = ∑ k ∈ T₀, F k := by
    dsimp only [T₀]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0
    · rw [if_neg (not_not_intro h)]
      simp only [F, h, Complex.ofReal_zero, zero_mul]
    · rw [if_pos h]
  rw [rawNonprincipalPointwiseBlock_eq_signed w X Y εK H P K G hε
    (rawSignedCompleteSupport H ε) T R (fun _ hh => rawSignedCompleteSupport_sign H ε hh) b]
  change ‖∑ k ∈ T, F k‖ ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ k ∈ T₀, A * (Real.sqrt (c.gcd k.natAbs) *
        rawNonprincipalDivisorTotal c k.natAbs P δ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hF)
    _ = A * ∑ k ∈ T₀, Real.sqrt (c.gcd k.natAbs) *
        rawNonprincipalDivisorTotal c k.natAbs P δ := by rw [Finset.mul_sum]
    _ ≤ A * (C_D * K * (c : ℝ) ^ (2 * η) *
        (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) :=
      mul_le_mul_of_nonneg_left
        (hweight c (NeZero.pos c) K P δ hK hδ.le T₀ hzero hbox) hA
    _ = _ := by
      dsimp only [A, A₀]
      calc
        _ = ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
            ((C_V * C_D) * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ J) * (P ^ (-(3 / 2 : ℝ)) * Real.sqrt (H * P)) *
            (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
            K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
            Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) := by ring
        _ = _ := by rw [rawNonprincipal_original_normalization hH.le hPpos]

#print axioms rawNonprincipalDivisorWeight
#print axioms rawNonprincipalDivisorTotal
#print axioms rawNonprincipalDivisorWeight_nonneg
#print axioms rawNonprincipalDivisorTotal_nonneg
#print axioms rawNonprincipalDivisorWeight_le
#print axioms rawNonprincipalDivisorTotal_card_bound
#print axioms rawNonprincipalDivisorTotal_small_power
#print axioms rawNonprincipalDivisorTotal_frequency_sum
#print axioms rawNonprincipal_sqrt_scale
#print axioms rawNonprincipalSignedFrequency_complete_divisor_bound
#print axioms rawNonprincipal_original_normalization
#print axioms rawNonprincipalPointwiseBlock_complete_bound

end EllipticFirstMoment
