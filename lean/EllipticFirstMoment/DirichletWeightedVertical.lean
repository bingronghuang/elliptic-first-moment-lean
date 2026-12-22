import EllipticFirstMoment.DirichletVerticalMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Weighted vertical integrals of the lifted cubic Dirichlet family

A continuous nonnegative function with interval integral at most `B * T ^ a`
has an integrable product with `(1 + |t|) ^ (-a - δ)` for every `δ > 0`.
We prove this using the central interval and disjoint dyadic shells, retaining
local integrability before every integral comparison and proving global
integrability before evaluating the sum of shell integrals.

The application uses the actual Dirichlet L-functions and the previously
derived lifted cubic first moment. Its only unformalized analytic input is
`DirichletMeanSquareInput`; no weighted integral estimate is assumed.

New development draft; not yet compiled or imported into the certified root.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical

namespace WeightedVertical

/-- A disjoint partition of the whole real axis, including its central part. -/
def shell : ℕ → Set ℝ
  | 0 => {t | |t| < 1}
  | n + 1 => {t | (2 : ℝ) ^ n ≤ |t| ∧ |t| < (2 : ℝ) ^ (n + 1)}

theorem measurableSet_shell (n : ℕ) : MeasurableSet (shell n) := by
  cases n with
  | zero =>
      exact (isOpen_lt continuous_abs continuous_const).measurableSet
  | succ n =>
      exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet

theorem shell_subset_Icc (n : ℕ) :
    shell n ⊆ Set.Icc (-((2 : ℝ) ^ n)) ((2 : ℝ) ^ n) := by
  intro t ht
  apply abs_le.mp
  cases n with
  | zero =>
      have ht' : |t| < 1 := ht
      simpa only [pow_zero] using ht'.le
  | succ n => exact ht.2.le

theorem shell_pairwiseDisjoint :
    Pairwise (fun i j : ℕ => Disjoint (shell i) (shell j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  cases i with
  | zero =>
      cases j with
      | zero => exact hij rfl
      | succ n =>
          have hi : |t| < 1 := hti
          have hj : (2 : ℝ) ^ n ≤ |t| := htj.1
          have hn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          exact (not_lt_of_ge (hn.trans hj)) hi
  | succ m =>
      cases j with
      | zero =>
          have hi : (2 : ℝ) ^ m ≤ |t| := hti.1
          have hj : |t| < 1 := htj
          have hm : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          exact (not_lt_of_ge (hm.trans hi)) hj
      | succ n =>
          rcases lt_or_gt_of_ne (show m ≠ n by omega) with hmn | hnm
          · have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact (not_lt_of_ge (hpow.trans htj.1)) hti.2
          · have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact (not_lt_of_ge (hpow.trans hti.1)) htj.2

theorem iUnion_shell : (⋃ n : ℕ, shell n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  by_cases ht : |t| < 1
  · exact Set.mem_iUnion.mpr ⟨0, ht⟩
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
      (le_of_not_gt ht) (by norm_num : (1 : ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨n + 1, hn, hn'⟩

theorem continuous_weight (e : ℝ) :
    Continuous (fun t : ℝ => (1 + |t|) ^ e) :=
  (continuous_const.add continuous_abs).rpow_const
    (fun t => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + |t|)))

theorem dyadic_weight_identity (a δ : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ (-a - δ) * ((2 : ℝ) ^ (n + 1)) ^ a =
      (2 : ℝ) ^ a * ((2 : ℝ) ^ (-δ)) ^ n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) n (-a - δ),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) (n + 1) a,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-δ) n,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- The whole-axis conclusion follows from interval bounds. The nonnegative
continuous function is an actual integrable function on each compact interval;
global integrability is part of the conclusion, not an implicit premise. -/
theorem integrable_weighted_of_interval_bound {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) {a δ B : ℝ}
    (ha : 0 ≤ a) (hδ : 0 < δ)
    (hbound : ∀ T : ℝ, 1 ≤ T →
      (∫ t : ℝ in Set.Icc (-T) T, f t) ≤ B * T ^ a) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-a - δ) * f t) ∧
      (∫ t : ℝ, (1 + |t|) ^ (-a - δ) * f t) ≤
        B * (1 + (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-δ))) := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ (-a - δ) * f t
  have hg : Continuous g := (continuous_weight (-a - δ)).mul hf
  have hg₀ (t : ℝ) : 0 ≤ g t :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf₀ t)
  have hgInt (n : ℕ) : IntegrableOn g (shell n) :=
    hg.integrableOn_Icc.mono_set (shell_subset_Icc n)
  have hfInt (n : ℕ) : IntegrableOn f (shell n) :=
    hf.integrableOn_Icc.mono_set (shell_subset_Icc n)
  have hinterval (n : ℕ) :
      (∫ t : ℝ in shell n, f t) ≤
        ∫ t : ℝ in Set.Icc (-((2 : ℝ) ^ n)) ((2 : ℝ) ^ n), f t :=
    setIntegral_mono_set hf.integrableOn_Icc
      (Filter.Eventually.of_forall hf₀)
      (Filter.Eventually.of_forall (shell_subset_Icc n))
  have hcentral : (∫ t : ℝ in shell 0, g t) ≤ B := by
    calc
      _ ≤ ∫ t : ℝ in shell 0, f t := by
        apply setIntegral_mono_on (hgInt 0) (hfInt 0) (measurableSet_shell 0)
        intro t ht
        have hw : (1 + |t|) ^ (-a - δ) ≤ 1 := by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow_of_nonpos zero_lt_one
              (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)
              (by linarith : -a - δ ≤ 0)
        exact (mul_le_mul_of_nonneg_right hw (hf₀ t)).trans_eq (one_mul (f t))
      _ ≤ ∫ t : ℝ in Set.Icc (-1) 1, f t := by
        simpa only [pow_zero] using hinterval 0
      _ ≤ B := by simpa only [Real.one_rpow, mul_one] using hbound 1 le_rfl
  have htail (n : ℕ) : (∫ t : ℝ in shell (n + 1), g t) ≤
      B * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-δ)) ^ n := by
    let c : ℝ := ((2 : ℝ) ^ n) ^ (-a - δ)
    have hc₀ : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    have hcompare : (∫ t : ℝ in shell (n + 1), g t) ≤
        c * ∫ t : ℝ in shell (n + 1), f t := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hgInt (n + 1)) ((hfInt (n + 1)).const_mul c)
        (measurableSet_shell (n + 1))
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (hf₀ t)
      exact Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) n)
        (ht.1.trans (by linarith : |t| ≤ 1 + |t|)) (by linarith : -a - δ ≤ 0)
    calc
      _ ≤ c * ∫ t : ℝ in shell (n + 1), f t := hcompare
      _ ≤ c * (B * ((2 : ℝ) ^ (n + 1)) ^ a) :=
        mul_le_mul_of_nonneg_left
          ((hinterval (n + 1)).trans
            (hbound ((2 : ℝ) ^ (n + 1)) (one_le_pow₀ (by norm_num)))) hc₀
      _ = B * (((2 : ℝ) ^ n) ^ (-a - δ) * ((2 : ℝ) ^ (n + 1)) ^ a) := by
        dsimp [c]
        ring
      _ = B * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-δ)) ^ n := by
        rw [dyadic_weight_identity]
        ring
  let M : ℕ → ℝ
    | 0 => B
    | n + 1 => B * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-δ)) ^ n
  have hr₀ : 0 ≤ (2 : ℝ) ^ (-δ) := Real.rpow_nonneg (by norm_num) _
  have hr₁ : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hMtail : Summable (fun n : ℕ => M (n + 1)) := by
    simpa only [M] using
      (summable_geometric_of_lt_one hr₀ hr₁).mul_left (B * (2 : ℝ) ^ a)
  have hM : Summable M := (summable_nat_add_iff 1).mp hMtail
  have hMsum : (∑' n : ℕ, M n) =
      B * (1 + (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-δ))) := by
    rw [hM.tsum_eq_zero_add]
    simp only [M]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    simp only [div_eq_mul_inv]
    ring
  have hpoint (n : ℕ) : (∫ t : ℝ in shell n, g t) ≤ M n := by
    cases n with
    | zero => exact hcentral
    | succ n => exact htail n
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ in shell n, g t) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg hg₀) hpoint hM
  have hnorm (t : ℝ) : ‖g t‖ = g t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ t)]
  have hsumNorm : Summable (fun n : ℕ => ∫ t : ℝ in shell n, ‖g t‖) := by
    simpa only [hnorm] using hsum
  have hgUnion : IntegrableOn g (⋃ n : ℕ, shell n) :=
    integrableOn_iUnion_of_summable_integral_norm hgInt hsumNorm
  have hgAll : Integrable g := by
    simpa only [iUnion_shell, integrableOn_univ] using hgUnion
  refine ⟨hgAll, ?_⟩
  calc
    (∫ t : ℝ, g t) = ∫ t : ℝ in ⋃ n : ℕ, shell n, g t := by
      rw [iUnion_shell, setIntegral_univ]
    _ = ∑' n : ℕ, ∫ t : ℝ in shell n, g t :=
      integral_iUnion measurableSet_shell shell_pairwiseDisjoint hgUnion
    _ ≤ ∑' n : ℕ, M n := hsum.tsum_le_tsum hpoint hM
    _ = _ := hMsum

end WeightedVertical

/-- The weighted vertical integral in `raw:one-k-generic`. The constant is
chosen before the moduli, the family of characters and the fixed twist.
The actual lifted cubic L-functions are retained throughout the statement. -/
theorem lifted_cube_L_weighted_integral_sqrt_moment (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ],
      ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      Integrable (fun t : ℝ => (1 + |t|) ^ (-1 - 2 * δ) *
        Real.sqrt (∑ χ ∈ s,
          ‖dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) t‖ ^ 2)) ∧
      (∫ t : ℝ, (1 + |t|) ^ (-1 - 2 * δ) * Real.sqrt (∑ χ ∈ s,
        ‖dirichletCriticalL ((DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ) t‖ ^ 2)) ≤
        C * (q : ℝ) ^ (1 / 2 + δ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := lifted_cube_L_integral_sqrt_moment hMS c₀ hc₀ hδ
  let K : ℝ := 1 + (2 : ℝ) ^ (1 + δ) / (1 - (2 : ℝ) ^ (-δ))
  have hr : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 < K := by
    have hden : 0 < 1 - (2 : ℝ) ^ (-δ) := sub_pos.mpr hr
    dsimp [K]
    positivity
  refine ⟨C₀ * K, mul_pos hC₀ hK, ?_⟩
  intro q ℓ _ _ hq hℓ s ξ
  let ρ (χ : DirichletCharacter ℂ q) :=
    (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ
  let f : ℝ → ℝ := fun t => Real.sqrt (∑ χ ∈ s, ‖dirichletCriticalL (ρ χ) t‖ ^ 2)
  have hf : Continuous f :=
    (continuous_finsetSum s (fun χ _ => (dirichletCriticalL_continuous (ρ χ)).norm.pow 2)).sqrt
  have h := WeightedVertical.integrable_weighted_of_interval_bound hf
    (fun t => Real.sqrt_nonneg _) (show 0 ≤ 1 + δ by linarith) hδ
    (B := C₀ * (q : ℝ) ^ (1 / 2 + δ))
    (fun T hT => hbound q ℓ hq hℓ s ξ T hT)
  have he : -(1 + δ) - δ = -1 - 2 * δ := by ring
  refine ⟨?_, ?_⟩
  · simpa only [he, f, ρ] using h.1
  · calc
      _ ≤ (C₀ * (q : ℝ) ^ (1 / 2 + δ)) * K := by
        simpa only [he, f, ρ, K] using h.2
      _ = (C₀ * K) * (q : ℝ) ^ (1 / 2 + δ) := by ring

#print axioms WeightedVertical.measurableSet_shell
#print axioms WeightedVertical.shell_subset_Icc
#print axioms WeightedVertical.shell_pairwiseDisjoint
#print axioms WeightedVertical.iUnion_shell
#print axioms WeightedVertical.continuous_weight
#print axioms WeightedVertical.dyadic_weight_identity
#print axioms WeightedVertical.integrable_weighted_of_interval_bound
#print axioms lifted_cube_L_weighted_integral_sqrt_moment

end EllipticFirstMoment
