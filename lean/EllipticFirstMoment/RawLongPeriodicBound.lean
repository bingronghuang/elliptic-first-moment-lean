import EllipticFirstMoment.RawOriginalCentralResidue
import EllipticFirstMoment.RawPeriodicBound

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The improved long-mean bound for the original normalized lattice average

The actual formal coefficient average is decomposed by Poisson into
its actual axis and four-sign blocks. Each block is exactly its full
central component plus its actual residue. The resulting estimate
has the small-g, large-g, pole and axis powers of long_first.tex.
All constants are chosen before the scales, varying period and data.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawLongPeriodicError (c Y P J : ℝ) : ℝ :=
  Real.sqrt J * (c ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
    c ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) +
  (c ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
    c ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J +
  (c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
    c ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) +
  c * Real.sqrt P / Real.sqrt Y

theorem rawLongPeriodicError_nonneg {c Y P J : ℝ}
    (hc : 0 ≤ c) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    0 ≤ rawLongPeriodicError c Y P J := by
  unfold rawLongPeriodicError
  positivity

/-- The full original r>1 average, rather than an assumed block family.
The three cited analytic inputs are Poisson and the two large sieves;
the Dirichlet L mean square is the fourth named classical input. -/
theorem raw_formal_long_periodic_bound_of_one_le
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y P J : ℝ, 1 ≤ Y → 1 ≤ P → 1 ≤ J → J ≤ Y →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      ‖(∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
          w ((n.1 : ℝ) / Y ^ (1 / 3 : ℝ), (n.2 : ℝ) / Real.sqrt Y) *
            ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ)‖ ≤
        C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * P) ^ η * rawLongPeriodicError (c : ℝ) Y P J := by
  obtain ⟨U_a, C_a, hC_a, haxis⟩ := raw_finite_periodic_axis_dyadic_bound_with_constant D hη
  obtain ⟨U_c, C_c, hC_c, hcentral⟩ := rawAllCentralFourSignedHeightBlock_bound hMS hLS D hη
  obtain ⟨U_p, C_p, hC_p, hpole⟩ := RawPrincipalPole.fourSignedBlock_divisor_height_bound hOLS D hη
  let U := U_a ∪ (U_c ∪ U_p)
  let C := C_a + C_c + C_p
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨U, C, hC, ?_⟩
  intro w Y P J hY hP hJ hJY c c₁ _ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  letI : ∀ r : R, NeZero (r : ℕ) := fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hA0 : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hc₀ : (2 ^ 7 * 3 ^ 7 : ℕ) ∣ c := by rw [hc]; exact Nat.dvd_mul_right _ _
  have hc8 : 8 ∣ c := (by norm_num : 8 ∣ (2 ^ 7 * 3 ^ 7 : ℕ)).trans hc₀
  have hc16 : 16 ∣ c := (by norm_num : 16 ∣ (2 ^ 7 * 3 ^ 7 : ℕ)).trans hc₀
  have hc3 : 3 ∣ c := (by norm_num : 3 ∣ (2 ^ 7 * 3 ^ 7 : ℕ)).trans hc₀
  have hR' : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6 :=
    fun r hr => ⟨(hRP r hr).1, (hRP r hr).2, (hR r hr).2.1, (hR r hr).2.2.1⟩
  have hR'' : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ c.Coprime r :=
    fun r hr => ⟨(hRP r hr).1, (hRP r hr).2, (hR r hr).2.2.2⟩
  obtain ⟨hcs, _, _, hcn⟩ := hcentral w P Y J hP hY hJ hJY c c₁ hc hc₁ hcop hsf hc8 G hG R hR' b C_b hC_b hb
  obtain ⟨hps, _, _, hpn⟩ := hpole w (Y ^ (1 / 3 : ℝ)) Y P hA0.le hY hP c hc16 hc3 G hG R hR' b C_b hC_b hb
  let E := ((c : ℝ) * Y * P) ^ η
  let M := C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E
  let A₀ := (c : ℝ) * Real.sqrt P / Real.sqrt Y
  let C₀ := Real.sqrt J * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
    (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) +
    ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
      (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J
  let P₀ := (c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
    (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hM : 0 ≤ M := by dsimp only [M, E]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hca : C_a ≤ C := by dsimp only [C]; linarith
  have hcc : C_c ≤ C := by dsimp only [C]; linarith
  have hcp : C_p ≤ C := by dsimp only [C]; linarith
  have hUa : (U_a.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U_a ⊆ U from Finset.subset_union_left)) w
  have hUc : (U_c.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U_c ⊆ U from Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)) w
  have hUp : (U_p.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U_p ⊆ U from Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)) w
  have hPcYP : P ≤ (c : ℝ) * Y * P := by
    have hh : 1 ≤ (c : ℝ) * Y := hc1.trans (le_mul_of_one_le_right hc0.le hY)
    exact le_mul_of_one_le_left hP0.le hh
  have hcPcYP : (c : ℝ) * P ≤ (c : ℝ) * Y * P := by
    have hh := le_mul_of_one_le_right (show 0 ≤ (c : ℝ) * P by positivity) hY
    convert hh using 1 <;> ring
  have hpower : P ^ (1 / 2 + η) ≤ Real.sqrt P * E := by
    rw [Real.rpow_add hP0, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP0.le hPcYP hη.le) (Real.sqrt_nonneg P)
  have hpolePower : ((c : ℝ) * P) ^ η ≤ E := Real.rpow_le_rpow (by positivity) hcPcYP hη.le
  let axis : ℂ := ∑ r : R,
    (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
      gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
      (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) (0, k))
  let central : ℂ := ∑' p : ℕ × ℕ, rawAllCentralFourSignedHeightBlock w Y P G p R b
  let pole : ℂ := ∑' p : ℕ × ℕ,
    RawPrincipalPole.fourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P G p R b
  have ha : ‖axis‖ ≤ C * M * A₀ := by
    have hh := haxis w c R hR G hG (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) hB0 P hP0 hRP C_b hC_b b hb
    refine hh.trans ?_
    calc
      _ ≤ C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * (Real.sqrt P * E) / Real.sqrt Y := by gcongr
      _ = _ := by dsimp only [M, A₀]; ring
  have hcfinal : ‖central‖ ≤ C * M * C₀ := by
    refine hcn.trans ?_
    calc
      _ ≤ C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E * C₀ := by gcongr
      _ = _ := by dsimp only [M]; ring
  have hpfinal : ‖pole‖ ≤ C * M * P₀ := by
    refine hpn.trans ?_
    calc
      _ ≤ C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E * P₀ := by gcongr
      _ = _ := by dsimp only [M]; ring
  have hblocks : (∑' p : ℕ × ℕ,
      rawPeriodicFourSignedDyadicBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) p G R b) = central + pole := by
    simp_rw [rawPeriodicFourSignedDyadicBlock_eq_central_add_residue w Y P _ hP0 G hG R b hR'']
    exact hcs.of_norm.tsum_add hps.of_norm
  have hsplit := raw_formal_average_eq_axis_add_signed_blocks poisson R hR G hG w
    (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) hA0 hB0 b
  rw [hblocks] at hsplit
  rw [hsplit]
  calc
    ‖axis + (central + pole)‖ ≤ ‖axis‖ + (‖central‖ + ‖pole‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ C * M * A₀ + (C * M * C₀ + C * M * P₀) := add_le_add ha (add_le_add hcfinal hpfinal)
    _ = _ := by dsimp only [M, E, A₀, C₀, P₀, rawLongPeriodicError]; ring

/-- The same constant covers every positive dyadic length; below one
the explicit r>1 support is empty, so no central estimate is needed. -/
theorem raw_formal_long_periodic_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y P J : ℝ, 1 ≤ Y → 0 < P → 1 ≤ J → J ≤ Y →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      ‖(∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
          w ((n.1 : ℝ) / Y ^ (1 / 3 : ℝ), (n.2 : ℝ) / Real.sqrt Y) *
            ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ)‖ ≤
        C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * P) ^ η * rawLongPeriodicError (c : ℝ) Y P J := by
  obtain ⟨U, C, hC, hbound⟩ := raw_formal_long_periodic_bound_of_one_le poisson hMS hLS hOLS D hη
  refine ⟨U, C, hC, ?_⟩
  intro w Y P J hY hP hJ hJY c c₁ _ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  by_cases hPone : 1 ≤ P
  · exact hbound w Y P J hY hPone hJ hJY c c₁ hc hc₁ hcop hsf G hG R hR hRP C_b hC_b b hb
  · have hRempty := raw_periodic_support_eq_empty_of_lt_one (lt_of_not_ge hPone) R
      (fun r hr => (hR r hr).1) (fun r hr => (hRP r hr).2)
    subst R
    have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    have herr := rawLongPeriodicError_nonneg (Nat.cast_nonneg c) (zero_le_one.trans hY)
      hP.le (zero_le_one.trans hJ)
    simp only [Finset.sum_empty, mul_zero, tsum_zero, zero_div, norm_zero]
    positivity

#print axioms rawLongPeriodicError
#print axioms rawLongPeriodicError_nonneg
#print axioms raw_formal_long_periodic_bound_of_one_le
#print axioms raw_formal_long_periodic_bound

end EllipticFirstMoment
