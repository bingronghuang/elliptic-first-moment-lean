import EllipticFirstMoment.RawFormalAverageSigned
import EllipticFirstMoment.RawFiniteAxisBound
import EllipticFirstMoment.RawOriginalDyadicSummation

set_option autoImplicit false

/-!
# The six-term periodic estimate for the original formal average

The original lattice sum has its finite formal coefficient sum inside.
Its exact Poisson decomposition is combined with the actual finite axis
bound and the absolute sum of the actual four-sign dyadic blocks.
The only analytic inputs are StandardPoissonTwo and DirichletMeanSquareInput.

The finite Schwartz seminorm family and positive constant are chosen
before all varying data. The coefficient constant is allowed to vanish.
For positive P below one, the explicit condition r > 1 makes the support
empty. No mean-value conclusion is supplied as a hypothesis.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The original formal average satisfies the six terms in raw:periodic-bound
when the dyadic parameter is at least one. -/
theorem raw_formal_periodic_bound_of_one_le
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ‖(∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) /
              (Real.sqrt r : ℂ)) / ((A * B : ℝ) : ℂ)‖ ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) *
              (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S_axis, C_axis, hC_axis, haxis⟩ :=
    raw_finite_periodic_axis_dyadic_bound_with_constant divisorPower hε
  obtain ⟨S_blocks, C_blocks, hC_blocks, hblocks⟩ :=
    rawPeriodicFourSignedDyadicBlock_summation_bound hMS c₀ hc₀ divisorPower hε
  let S : Finset (ℕ × ℕ) := S_axis ∪ S_blocks
  refine ⟨S, C_axis + C_blocks, add_pos hC_axis hC_blocks, ?_⟩
  intro w A B P hA hB hP c c₁ _ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  letI : ∀ r : R, NeZero (r : ℕ) :=
    fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hcR : 1 ≤ (c : ℝ) := Nat.cast_le.mpr (show 1 ≤ c from NeZero.pos c)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hPpos : 0 < P := by linarith
  let U : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hU : 0 ≤ U := apply_nonneg _ _
  have hS_axis : (S_axis.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp
      (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
        (show S_axis ⊆ S from Finset.subset_union_left)) w
  have hS_blocks : (S_blocks.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ U :=
    Seminorm.le_def.mp
      (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
        (show S_blocks ⊆ S from Finset.subset_union_right)) w
  let E : ℝ := ((c : ℝ) * P * A * B) ^ ε
  let X : ℝ := (c : ℝ) * Real.sqrt P / B
  let F : ℝ := Real.sqrt (c : ℝ) * Real.sqrt P / A +
    ((c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (Real.sqrt A * B ^ 2) +
      (c : ℝ) ^ (3 / 2 : ℝ) * P / (Real.sqrt A * B) +
      (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (A ^ 2 * B) +
      (c : ℝ) ^ (3 / 2 : ℝ) * P / A ^ 2)
  let M : ℝ := C_b * U * E
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hPscale : P ≤ (c : ℝ) * P * A * B := by
    calc
      P = 1 * P := by ring
      _ ≤ (c : ℝ) * P := mul_le_mul_of_nonneg_right hcR hPpos.le
      _ ≤ (c : ℝ) * P * A := le_mul_of_one_le_right (by positivity) hA
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
  have hpower : P ^ (1 / 2 + ε) ≤ Real.sqrt P * E := by
    calc
      _ = Real.sqrt P * P ^ ε := by
        rw [Real.rpow_add hPpos, ← Real.sqrt_eq_rpow P]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hPpos.le hPscale hε.le) (Real.sqrt_nonneg P)
  let axis : ℂ := ∑ r : R,
    (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
      gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
      (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k))
  let blocks : ℂ := ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G R b
  have haxis_initial : ‖axis‖ ≤
      C_axis * C_b * (S_axis.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) * P ^ (1 / 2 + ε) / B :=
    haxis w c R hR G hG A B hBpos P hPpos hRP C_b hC_b b hb
  have haxis_final : ‖axis‖ ≤ C_axis * M * X := by
    calc
      _ ≤ C_axis * C_b * (S_axis.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * P ^ (1 / 2 + ε) / B := haxis_initial
      _ ≤ C_axis * C_b * U * (c : ℝ) * P ^ (1 / 2 + ε) / B :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_axis (mul_nonneg hC_axis.le hC_b))
              hcpos.le)
            (Real.rpow_nonneg hPpos.le _)) hBpos.le
      _ ≤ C_axis * C_b * U * (c : ℝ) * (Real.sqrt P * E) / B :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpower (by positivity)) hBpos.le
      _ = _ := by dsimp only [M, X]; ring
  have hR_blocks : ∀ r ∈ R,
      P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6 :=
    fun r hr => ⟨(hRP r hr).1, (hRP r hr).2, (hR r hr).2.1, (hR r hr).2.2.1⟩
  have hRc : ∀ r ∈ R, r.Coprime c := fun r hr => (hR r hr).2.2.2.symm
  obtain ⟨hs, _hfinite, htotal⟩ :=
    hblocks w A B P hA hB hP c c₁ hc hc₁ hcop hsf G hG R hR_blocks hRc C_b hC_b b hb
  have hblocks_initial : ‖blocks‖ ≤
      C_blocks * C_b * (S_blocks.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E * F :=
    (norm_tsum_le_tsum_norm hs).trans htotal
  have hblocks_final : ‖blocks‖ ≤ C_blocks * M * F := by
    calc
      _ ≤ C_blocks * C_b * (S_blocks.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E * F :=
        hblocks_initial
      _ ≤ C_blocks * C_b * U * E * F :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS_blocks (mul_nonneg hC_blocks.le hC_b)) hE) hF
      _ = _ := by dsimp only [M]; ring
  have hsplit :
      (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) /
            (Real.sqrt r : ℂ)) / ((A * B : ℝ) : ℂ) = axis + blocks :=
    raw_formal_average_eq_axis_add_signed_blocks poisson R hR G hG w A B hApos hBpos b
  calc
    _ = ‖axis + blocks‖ := congrArg norm hsplit
    _ ≤ ‖axis‖ + ‖blocks‖ := norm_add_le _ _
    _ ≤ C_axis * M * X + C_blocks * M * F := add_le_add haxis_final hblocks_final
    _ ≤ (C_axis + C_blocks) * M * (X + F) := by
      nlinarith [mul_nonneg (mul_nonneg hC_axis.le hM) hF,
        mul_nonneg (mul_nonneg hC_blocks.le hM) hX]
    _ = _ := by dsimp only [M, U, E, X, F]; ring

/-- A natural-number dyadic support with r > 1 is empty for P < 1.
The explicit lower bound on r is essential to this statement. -/
theorem raw_periodic_support_eq_empty_of_lt_one {P : ℝ} (hP : P < 1)
    (R : Finset ℕ) (hR : ∀ r ∈ R, 1 < r)
    (hupper : ∀ r ∈ R, (r : ℝ) ≤ 2 * P) : R = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have htwo : (2 : ℝ) ≤ (r : ℝ) :=
    Nat.cast_le.mpr (show 2 ≤ r from hR r hr)
  have hrupper := hupper r hr
  linarith

/-- The six-term bound for every positive dyadic parameter, including
the empty-support range below one, with the same uniform constant. -/
theorem raw_formal_periodic_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ‖(∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) /
              (Real.sqrt r : ℂ)) / ((A * B : ℝ) : ℂ)‖ ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) *
              (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S, C, hC, hbound⟩ :=
    raw_formal_periodic_bound_of_one_le poisson hMS c₀ hc₀ divisorPower hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP c c₁ _ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  by_cases hPone : 1 ≤ P
  · exact hbound w A B P hA hB hPone c c₁ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  · have hRempty : R = ∅ := raw_periodic_support_eq_empty_of_lt_one
      (lt_of_not_ge hPone) R (fun r hr => (hR r hr).1) (fun r hr => (hRP r hr).2)
    subst R
    have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
    have hApos : 0 < A := by linarith
    have hBpos : 0 < B := by linarith
    simp only [Finset.sum_empty, mul_zero, tsum_zero, zero_div, norm_zero]
    positivity

/-- The manuscript's fixed period at 2 and 3. Coprimality of r with 6
and coprimality of the two period factors are derived from the stated
conditions on c₁ and r, rather than imposed as additional inputs. -/
theorem raw_formal_periodic_bound_fixed_period
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ →
        Squarefree c₁ → c₁.Coprime 6 →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime c) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ‖(∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) /
              (Real.sqrt r : ℂ)) / ((A * B : ℝ) : ℂ)‖ ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) *
              (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S, C, hC, hbound⟩ := raw_formal_periodic_bound
    poisson hMS (2 ^ 7 * 3 ^ 7) (by norm_num) divisorPower hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP c c₁ _ hc hsf hc₁6 G hG R hR hRP C_b hC_b b hb
  have hc₁pos : 0 < c₁ := Nat.pos_of_ne_zero hsf.ne_zero
  have h2 : Nat.Coprime 2 c₁ := (hc₁6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : Nat.Coprime 3 c₁ := (hc₁6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hcop : (2 ^ 7 * 3 ^ 7 : ℕ).Coprime c₁ :=
    (h2.pow_left 7).mul_left (h3.pow_left 7)
  have hc₀c : (2 ^ 7 * 3 ^ 7 : ℕ) ∣ c := by
    rw [hc]
    exact Nat.dvd_mul_right _ _
  have h6c : 6 ∣ c :=
    (by norm_num : 6 ∣ (2 ^ 7 * 3 ^ 7 : ℕ)).trans hc₀c
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r :=
    fun r hr => ⟨(hR r hr).1, (hR r hr).2.1,
      (hR r hr).2.2.of_dvd_right h6c, (hR r hr).2.2.symm⟩
  exact hbound w A B P hA hB hP c c₁ hc hc₁pos hcop hsf G hG R hRfull hRP C_b hC_b b hb

#print axioms raw_formal_periodic_bound_of_one_le
#print axioms raw_periodic_support_eq_empty_of_lt_one
#print axioms raw_formal_periodic_bound
#print axioms raw_formal_periodic_bound_fixed_period

end EllipticFirstMoment
