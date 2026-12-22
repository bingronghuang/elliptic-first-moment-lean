import EllipticFirstMoment.RawLargeGCentralBranch
import EllipticFirstMoment.RawNonprincipalDivisorTotal

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The actual large-g divisor cutoff in the complete central sum

The cutoff is on the divisibility cube root g0, not on g. Every
original divisor pair and every central character is retained. The
factor 1/sqrt(J) is extracted before the divisor and frequency sums.
Only the classical Dirichlet mean square is an analytic input.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawLargeGDivisorTotal (c n : ℕ) (P δ J : ℝ) : ℝ :=
  ∑ g : (c * n ^ 2).divisors,
    if J < (cubeDivisorRoot g.val : ℝ) then
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        rawNonprincipalDivisorWeight c n P δ g e
    else 0

theorem rawLargeGDivisorTotal_nonneg (c n : ℕ) (P δ J : ℝ) :
    0 ≤ rawLargeGDivisorTotal c n P δ J := by
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · exact Finset.sum_nonneg (fun e _ => rawNonprincipalDivisorWeight_nonneg c n P δ g e)
  · exact le_rfl

/-- The gain is proved for each original divisor pair before counting. -/
theorem rawLargeGDivisorWeight_le {c n : ℕ} (P : ℝ) {δ J : ℝ}
    (hδ : 0 ≤ δ) (hJ : 0 < J) (g : (c * n ^ 2).divisors)
    (hg : J < (cubeDivisorRoot g.val : ℝ))
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) :
    rawNonprincipalDivisorWeight c n P δ g e ≤
      (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
        ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) / Real.sqrt J := by
  have hq : ((c * n ^ 2 / g.val : ℕ) : ℝ) ≤ (c * n ^ 2 : ℕ) := by
    exact_mod_cast Nat.div_le_self (c * n ^ 2) g.val
  have hD : J ≤ ((cubeDivisorRoot g.val * e.val : ℕ) : ℝ) := by
    have he : (1 : ℝ) ≤ e.val := Nat.cast_le.mpr (Nat.pos_of_mem_divisors e.property)
    calc
      J ≤ (cubeDivisorRoot g.val : ℝ) := hg.le
      _ ≤ (cubeDivisorRoot g.val : ℝ) * (e.val : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) he
      _ = _ := by push_cast; rfl
  unfold rawNonprincipalDivisorWeight
  exact div_le_div₀
    (show 0 ≤ Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
      ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ) by positivity)
    (mul_le_mul (Real.sqrt_le_sqrt (add_le_add hq le_rfl))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
    (Real.sqrt_pos.mpr hJ) (Real.sqrt_le_sqrt hD)

theorem rawLargeGDivisorTotal_card_bound {c n : ℕ} (hc : 0 < c)
    (P : ℝ) {δ J : ℝ} (hδ : 0 ≤ δ) (hJ : 0 < J) :
    rawLargeGDivisorTotal c n P δ J ≤
      ((c * n ^ 2).divisors.card : ℝ) * (c.divisors.card : ℝ) *
        (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
          ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) / Real.sqrt J := by
  let M := (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
    ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) / Real.sqrt J
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hecard (g : (c * n ^ 2).divisors) :
      ((c / c.gcd (cubeDivisorRoot g.val)).divisors.card : ℝ) ≤ c.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne'
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c (cubeDivisorRoot g.val))))
  calc
    _ ≤ ∑ _g : (c * n ^ 2).divisors, (c.divisors.card : ℝ) * M := by
      apply Finset.sum_le_sum
      intro g _
      split_ifs with hg
      · calc
          _ ≤ ∑ _e : (c / c.gcd (cubeDivisorRoot g.val)).divisors, M :=
            Finset.sum_le_sum (fun e _ => rawLargeGDivisorWeight_le P hδ hJ g hg e)
          _ = ((c / c.gcd (cubeDivisorRoot g.val)).divisors.card : ℝ) * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hecard g) hM
      · positivity
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      dsimp only [M]
      ring

theorem rawLargeGDivisorTotal_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ c n : ℕ, 0 < c → 0 < n →
      ∀ P δ J : ℝ, 0 ≤ δ → 0 < J →
      rawLargeGDivisorTotal c n P δ J ≤
        (C * (c : ℝ) ^ η * ((c * n ^ 2 : ℕ) : ℝ) ^ (η + 2 * δ) *
          Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P)) / Real.sqrt J := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨C * C, mul_pos hC hC, ?_⟩
  intro c n hc hn P δ J hδ hJ
  have hQ : 0 < c * n ^ 2 := Nat.mul_pos hc (pow_pos hn 2)
  have hQR : (0 : ℝ) < (c * n ^ 2 : ℕ) := Nat.cast_pos.mpr hQ
  refine (rawLargeGDivisorTotal_card_bound hc P hδ hJ).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg J)
  calc
    _ ≤ (C * ((c * n ^ 2 : ℕ) : ℝ) ^ η) * (C * (c : ℝ) ^ η) *
        (Real.sqrt (((c * n ^ 2 : ℕ) : ℝ) + P) *
          ((c * n ^ 2 : ℕ) : ℝ) ^ (2 * δ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hdiv (c * n ^ 2) hQ) (hdiv c hc)
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [Real.rpow_add hQR]; ring

/-- The complete original signed k support has the same gain. -/
theorem rawLargeGDivisorTotal_frequency_sum {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c →
      ∀ K P δ J : ℝ, 0 < K → 0 ≤ δ → 0 < J →
      ∀ T : Finset ℤ, (∀ k ∈ T, k ≠ 0) →
        (∀ k ∈ T, |(k : ℝ)| ≤ 4 * K) →
      (∑ k ∈ T, Real.sqrt (c.gcd k.natAbs) *
        rawLargeGDivisorTotal c k.natAbs P δ J) ≤
        (C * K * (c : ℝ) ^ (2 * η) *
          (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) / Real.sqrt J := by
  obtain ⟨C_D, hC_D, hD⟩ := rawLargeGDivisorTotal_small_power hη
  obtain ⟨C_G, hC_G, hG⟩ := periodic_fourier_gcd_frequency_sum hη
  refine ⟨2 * C_D * C_G, by positivity, ?_⟩
  intro c hc K P δ J hK hδ hJ T hzero hbox
  let M := (C_D * (c : ℝ) ^ η *
    (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
      Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) / Real.sqrt J
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have htotal (k : ℤ) (hk : k ∈ T) : rawLargeGDivisorTotal c k.natAbs P δ J ≤ M := by
    have hkN : 0 < k.natAbs := Int.natAbs_pos.mpr (hzero k hk)
    have hn : (k.natAbs : ℝ) ≤ 4 * K := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hbox k hk
    have hQ : ((c * k.natAbs ^ 2 : ℕ) : ℝ) ≤ 16 * (c : ℝ) * K ^ 2 := by
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg k.natAbs) hn 2
      have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg c)
      push_cast
      nlinarith
    refine (hD c k.natAbs hc hkN P δ J hδ hJ).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg J)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by positivity)) (by positivity))
      (Real.sqrt_le_sqrt (add_le_add hQ le_rfl)) (Real.sqrt_nonneg _) (by positivity)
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
    _ ≤ (C_G * (2 * K) * (c : ℝ) ^ η) * M := mul_le_mul_of_nonneg_right hgcd hM
    _ = _ := by
      dsimp only [M]
      rw [show (c : ℝ) ^ (2 * η) = (c : ℝ) ^ η * (c : ℝ) ^ η by
        rw [show 2 * η = η + η by ring, Real.rpow_add (Nat.cast_pos.mpr hc)]]
      ring

/-- Original frequency sum with all central characters and the literal cutoff. -/
noncomputable def rawLargeGCentralSignedFrequency
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ g : (c * k.natAbs ^ 2).divisors,
    if J < (cubeDivisorRoot g.val : ℝ) then
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b
    else 0

theorem rawLargeGCentralSignedFrequency_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower B : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Set.Icc (1 : ℝ) 4 →
        (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P J : ℝ, 0 < H → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ k : ℤ, k ≠ 0 → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ‖rawLargeGCentralSignedFrequency w X Y κ εK H P J G k ε R b‖ ≤
        (P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
          ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * Real.sqrt (H * P) *
          (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ) *
          rawLargeGDivisorTotal c k.natAbs P δ J := by
  obtain ⟨S, C, hC, hbranch⟩ := rawAllCentralSignedBranch_bound hMS c₀ hc₀ divisorPower B hδ hδ₁
  refine ⟨S, C, hC, ?_⟩
  intro X Y κ εK hX hY hκ hεK w H P J hH hP c c₁ _ hc hc₁ hcop hsf
    k hk ε hε R hR C_b hC_b b hb G hG
  letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  let A := P ^ (-(3 / 2 : ℝ)) * Real.sqrt (c.gcd k.natAbs) *
    ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
    (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ B) * Real.sqrt (H * P) *
    (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ
  have hterm (g : (c * k.natAbs ^ 2).divisors)
      (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) :
      ‖rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b‖ ≤
        A * rawNonprincipalDivisorWeight c k.natAbs P δ g e := by
    have hh := hbranch X Y κ εK hX hY hκ hεK w H P hH hP
      c c₁ hc hc₁ hcop hsf k hk g e ε hε R hR C_b hC_b b hb G hG
    dsimp only at hh
    refine hh.trans_eq ?_
    rw [rawNonprincipal_sqrt_scale hH.le hPpos.le]
    dsimp only [A, rawNonprincipalDivisorWeight]
    ring
  change ‖rawLargeGCentralSignedFrequency w X Y κ εK H P J G k ε R b‖ ≤
    A * rawLargeGDivisorTotal c k.natAbs P δ J
  unfold rawLargeGCentralSignedFrequency rawLargeGDivisorTotal
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
  split_ifs
  · rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ => hterm g e))
  · simp only [norm_zero, mul_zero, le_refl]

#print axioms rawLargeGDivisorTotal
#print axioms rawLargeGDivisorTotal_nonneg
#print axioms rawLargeGDivisorWeight_le
#print axioms rawLargeGDivisorTotal_card_bound
#print axioms rawLargeGDivisorTotal_small_power
#print axioms rawLargeGDivisorTotal_frequency_sum
#print axioms rawLargeGCentralSignedFrequency
#print axioms rawLargeGCentralSignedFrequency_bound

end EllipticFirstMoment
