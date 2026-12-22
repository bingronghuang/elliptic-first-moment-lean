import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.CardIntervalMod

/-!
# Finite Dirichlet-character moments

The characters below are mathlib's actual Dirichlet characters. Orthogonality
is proved in mathlib and used here as a theorem, not assumed as a hypothesis.
This supplies the finite-character part of `raw:finite-dp-moment`.
-/

namespace EllipticFirstMoment

open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- Orthogonality with complex conjugation on unit residues. -/
theorem dirichlet_unit_orthogonality (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (a : ZMod q)) * χ (b : ZMod q)) =
        if a = b then (q.totient : ℂ) else 0 := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
    ZMod.inv_coe_unit, Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b : ZMod q))

/-- Exact Parseval identity for the character transform on unit residues. -/
theorem dirichlet_unit_parseval (a : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ u : (ZMod q)ˣ, a u * χ (u : ZMod q)‖ ^ 2) =
        (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖a u‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (star (a v) * a u) *
          (star (χ (v : ZMod q)) * χ (u : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact mul_mul_mul_comm (star (a v)) (star (χ (v : ZMod q)))
        (a u) (χ (u : ZMod q))
    _ = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (star (a v) * a u) *
          ∑ χ : DirichletCharacter ℂ q,
            star (χ (v : ZMod q)) * χ (u : ZMod q) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by
      simp_rw [dirichlet_unit_orthogonality]
      simp [mul_comm]

/-- Cauchy--Schwarz for an arbitrary finite sum of complex coefficients. -/
theorem complex_norm_sum_sq_le_card_mul_sum_sq {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖a i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
        (norm_sum_le _ _)
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖a i‖)

/-- The finite Dirichlet-character second moment with an explicit upper bound
on the number of indices in every unit residue class. No hypothesis concerning
orthogonality, cancellation, or the coefficient size is assumed. -/
theorem dirichlet_character_moment_le_of_fiber_card_le {ι : Type*}
    (s : Finset ι) (residue : ι → (ZMod q)ˣ) (a : ι → ℂ)
    (fiberBound : ℝ)
    (hfiber : ∀ u : (ZMod q)ˣ,
      ((s.filter (fun i => residue i = u)).card : ℝ) ≤ fiberBound) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ i ∈ s, a i * χ (residue i : ZMod q)‖ ^ 2) ≤
        (q.totient : ℝ) * fiberBound * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  let A : (ZMod q)ˣ → ℂ := fun u => ∑ i ∈ s with residue i = u, a i
  have hpoly (χ : DirichletCharacter ℂ q) :
      (∑ i ∈ s, a i * χ (residue i : ZMod q)) =
        ∑ u : (ZMod q)ˣ, A u * χ (u : ZMod q) := by
    calc
      _ = ∑ u : (ZMod q)ˣ, ∑ i ∈ s with residue i = u,
          a i * χ (residue i : ZMod q) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun _ _ => Finset.mem_univ _) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [A]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
  have hA : (∑ u : (ZMod q)ˣ, ‖A u‖ ^ 2) ≤
      fiberBound * ∑ i ∈ s, ‖a i‖ ^ 2 := by
    calc
      _ ≤ ∑ u : (ZMod q)ˣ, fiberBound *
          ∑ i ∈ s with residue i = u, ‖a i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro u _
        exact (complex_norm_sum_sq_le_card_mul_sum_sq _ a).trans
          (mul_le_mul_of_nonneg_right (hfiber u)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to
          (fun _ _ => Finset.mem_univ _) _
  simp_rw [hpoly]
  rw [dirichlet_unit_parseval]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg q.totient)

/-- The same estimate for arbitrary residues, including nonunits. Their
contribution vanishes by the definition of genuine Dirichlet characters. -/
theorem dirichlet_character_moment_le {ι : Type*}
    (s : Finset ι) (residue : ι → ZMod q) (a : ι → ℂ)
    (fiberBound : ℝ)
    (hfiber : ∀ u : (ZMod q)ˣ,
      ((s.filter (fun i => residue i = (u : ZMod q))).card : ℝ) ≤ fiberBound) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ i ∈ s, a i * χ (residue i)‖ ^ 2) ≤
        (q.totient : ℝ) * fiberBound * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  let t := s.filter (fun i => IsUnit (residue i))
  let r : ι → (ZMod q)ˣ := fun i =>
    if h : IsUnit (residue i) then h.unit else 1
  have hr (i : ι) (hi : i ∈ t) : (r i : ZMod q) = residue i := by
    have hu := (Finset.mem_filter.mp hi).2
    simp only [r, dite_eq_left hu, IsUnit.unit_spec]
  have hf (u : (ZMod q)ˣ) :
      ((t.filter (fun i => r i = u)).card : ℝ) ≤ fiberBound := by
    apply le_trans _ (hfiber u)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hit, heu⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hit).1, (hr i hit).symm.trans (congrArg Units.val heu)⟩
  have hpoly (χ : DirichletCharacter ℂ q) :
      (∑ i ∈ s, a i * χ (residue i)) =
        ∑ i ∈ t, a i * χ (r i : ZMod q) := by
    calc
      _ = ∑ i ∈ t, a i * χ (residue i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i his hit
        have hu : ¬ IsUnit (residue i) := fun h =>
          hit (Finset.mem_filter.mpr ⟨his, h⟩)
        rw [MulChar.map_nonunit χ hu, mul_zero]
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [hr i hi]
  have hB : 0 ≤ fiberBound :=
    (Nat.cast_nonneg _).trans (hfiber 1)
  have hnorm : (∑ i ∈ t, ‖a i‖ ^ 2) ≤ ∑ i ∈ s, ‖a i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  simp_rw [hpoly]
  exact (dirichlet_character_moment_le_of_fiber_card_le t r a fiberBound hf).trans
    (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (Nat.cast_nonneg _) hB))

/-- An explicit `q + N` character-moment bound for any set of natural-number
indices contained in `[0,N)`. Thus a dyadic interval has a bound of the same
order as `q + P`, uniformly in all complex coefficients. -/
theorem dirichlet_character_moment_range_le
    (s : Finset ℕ) (N : ℕ) (hs : s ⊆ Finset.range N) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2) ≤
        ((q + N : ℕ) : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hfiber (u : (ZMod q)ˣ) :
      ((s.filter (fun n : ℕ => (n : ZMod q) = (u : ZMod q))).card : ℝ) ≤
        ((N / q + 1 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    calc
      _ ≤ ((Finset.range N).filter (fun n => n ≡ (u : ZMod q).val [MOD q])).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨hns, hnu⟩ := Finset.mem_filter.mp hn
        apply Finset.mem_filter.mpr
        refine ⟨hs hns, ?_⟩
        apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
        exact hnu.trans (ZMod.natCast_zmod_val (u : ZMod q)).symm
      _ = N / q + if (u : ZMod q).val % q < N % q then 1 else 0 := by
        rw [← Nat.count_eq_card_filter_range]
        exact Nat.count_modEq_card N hq (u : ZMod q).val
      _ ≤ N / q + 1 := by
        apply Nat.add_le_add_left
        split_ifs <;> decide
  have hcoeffNat : q.totient * (N / q + 1) ≤ q + N := by
    calc
      _ ≤ q * (N / q + 1) := Nat.mul_le_mul_right _ (Nat.totient_le q)
      _ = q * (N / q) + q := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ N + q := Nat.add_le_add_right (Nat.mul_div_le N q) q
      _ = _ := Nat.add_comm _ _
  have hcoeff : (q.totient : ℝ) * ((N / q + 1 : ℕ) : ℝ) ≤
      ((q + N : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hcoeffNat
  exact (dirichlet_character_moment_le s (fun n : ℕ => (n : ZMod q)) a _ hfiber).trans
    (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms dirichlet_unit_orthogonality
#print axioms dirichlet_unit_parseval
#print axioms complex_norm_sum_sq_le_card_mul_sum_sq
#print axioms dirichlet_character_moment_le_of_fiber_card_le
#print axioms dirichlet_character_moment_le
#print axioms dirichlet_character_moment_range_le

end EllipticFirstMoment
