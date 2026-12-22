import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Bounded partial sums of an actual nonprincipal Dirichlet character

A full period sums to zero. Removing complete periods leaves fewer than
q terms, each of norm at most one. The resulting real step function and
its truncation to x>1 are measurable, bounded by q and locally integrable.
These facts are proved for the existing DirichletCharacter definition.
No partial-sum bound is introduced as an unproved input.

This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

theorem nonprincipal_character_sum_period {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ i ∈ Finset.range q, χ ((i + 1 : ℕ) : ZMod q)) = 0 := by
  have heq : (∑ i ∈ Finset.range q, χ ((i + 1 : ℕ) : ZMod q)) =
      ∑ x : ZMod q, χ x := by
    refine Finset.sum_bij (fun i _ => (i : ZMod q) + 1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have hc : (i : ZMod q) = (j : ZMod q) := add_right_cancel hij
      have hv := congrArg ZMod.val hc
      simpa only [ZMod.val_natCast,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using hv
    · intro x hx
      refine ⟨(x - 1).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      simp only [ZMod.natCast_zmod_val, sub_add_cancel]
    · intro i hi
      simp only [Nat.cast_add, Nat.cast_one]
  rw [heq]
  exact MulChar.sum_eq_zero_of_ne_one hχ

theorem nonprincipal_character_sum_multiple_periods {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (m : ℕ) :
    (∑ i ∈ Finset.range (q * m), χ ((i + 1 : ℕ) : ZMod q)) = 0 := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Nat.mul_succ, Finset.sum_range_add, hm, zero_add]
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        using nonprincipal_character_sum_period χ hχ

theorem nonprincipal_character_sum_remainder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, χ ((i + 1 : ℕ) : ZMod q)) =
      ∑ i ∈ Finset.range (N % q), χ ((i + 1 : ℕ) : ZMod q) := by
  conv_lhs => rw [← Nat.div_add_mod N q]
  rw [Finset.sum_range_add, nonprincipal_character_sum_multiple_periods χ hχ, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

theorem nonprincipal_character_sum_range_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, χ ((i + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  rw [nonprincipal_character_sum_remainder χ hχ]
  calc
    _ ≤ ∑ i ∈ Finset.range (N % q), ‖χ ((i + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (N % q), (1 : ℝ) :=
      Finset.sum_le_sum (fun i hi => χ.norm_le_one _)
    _ = (N % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by
      exact_mod_cast (Nat.mod_lt N (Nat.pos_of_ne_zero (NeZero.ne q))).le

theorem sum_Icc_one_eq_sum_range_add_one (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n) = ∑ i ∈ Finset.range N, a (i + 1) := by
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc]
    have hi' := Finset.mem_range.mp hi
    omega
  · intro i hi j hj hij
    omega
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    refine ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl

theorem nonprincipal_character_sum_Icc_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  rw [sum_Icc_one_eq_sum_range_add_one]
  exact nonprincipal_character_sum_range_norm_le χ hχ N

noncomputable def dirichletPartialSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q)

noncomputable def dirichletAbelAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (dirichletPartialSum χ)

theorem dirichletPartialSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (dirichletPartialSum χ) :=
  (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q))).comp
    Nat.measurable_floor

theorem dirichletAbelAmplitude_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (dirichletAbelAmplitude χ) :=
  (dirichletPartialSum_measurable χ).indicator measurableSet_Ioi

theorem dirichletPartialSum_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) :
    ‖dirichletPartialSum χ x‖ ≤ (q : ℝ) :=
  nonprincipal_character_sum_Icc_norm_le χ hχ ⌊x⌋₊

theorem dirichletAbelAmplitude_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) :
    ‖dirichletAbelAmplitude χ x‖ ≤ (q : ℝ) := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · simpa only [dirichletAbelAmplitude, Set.indicator_of_mem hx] using
      dirichletPartialSum_norm_le χ hχ x
  · simp only [dirichletAbelAmplitude, Set.indicator_of_notMem hx, norm_zero]
    exact Nat.cast_nonneg q

theorem dirichletAbelAmplitude_zero_of_le_one {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : x ≤ 1) :
    dirichletAbelAmplitude χ x = 0 := by
  exact Set.indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx) _

theorem dirichletAbelAmplitude_locallyIntegrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrable (dirichletAbelAmplitude χ) (volume : Measure ℝ) := by
  apply (locallyIntegrable_iff (f := dirichletAbelAmplitude χ)
    (μ := (volume : Measure ℝ))).mpr
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_ne_top
    (dirichletAbelAmplitude_measurable χ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => dirichletAbelAmplitude_norm_le χ hχ x))

#print axioms nonprincipal_character_sum_period
#print axioms nonprincipal_character_sum_multiple_periods
#print axioms nonprincipal_character_sum_remainder
#print axioms nonprincipal_character_sum_range_norm_le
#print axioms sum_Icc_one_eq_sum_range_add_one
#print axioms nonprincipal_character_sum_Icc_norm_le
#print axioms dirichletPartialSum_measurable
#print axioms dirichletAbelAmplitude_measurable
#print axioms dirichletPartialSum_norm_le
#print axioms dirichletAbelAmplitude_norm_le
#print axioms dirichletAbelAmplitude_zero_of_le_one
#print axioms dirichletAbelAmplitude_locallyIntegrable

end EllipticFirstMoment
