import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.NumberTheory.Real.Irrational

/-!
# Uniform separation of quadratic generators

This file uses the concrete integral quadratic algebra with relation
`ω² = A + B*ω`.  Equal nonzero norms of associated elements force the
quotient unit to have norm one.  Its integral trace gives a separation
constant independent of the quadratic order.
-/

namespace EllipticFirstMoment

/-- An integral trace gives a uniform gap for a positive norm-one unit. -/
theorem two_le_of_integral_trace {u v : ℝ} {t : ℤ}
    (hu : 1 < u) (hn : u * v = 1) (ht : u + v = (t : ℝ)) : 2 ≤ u := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hv0 : 0 < v := (mul_pos_iff.mp (show 0 < u * v by rw [hn]; norm_num)).resolve_right
    (fun h => (not_lt_of_ge hu0.le) h.1) |>.2
  have htrace : 2 < u + v := by
    by_contra h
    have hs := sq_pos_of_pos (sub_pos.mpr hu)
    have hm := mul_nonpos_of_nonneg_of_nonpos hu0.le
      (show u + v - 2 ≤ 0 by linarith)
    nlinarith
  have ht2 : (2 : ℤ) < t := by exact_mod_cast (show (2 : ℝ) < (t : ℝ) by linarith)
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ t by omega)
  have hv1 : v < 1 := by nlinarith [mul_pos (sub_pos.mpr hu) hv0]
  linarith

variable {A B : ℤ}

theorem quadratic_embedding_norm (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (z : QuadraticAlgebra ℤ A B) :
    σ z * σ (star z) = (z.norm : ℝ) := by
  have h := congrArg σ (QuadraticAlgebra.algebraMap_norm_eq_mul_star z)
  change σ (z.norm : QuadraticAlgebra ℤ A B) = σ (z * star z) at h
  simpa only [map_mul, map_intCast] using h.symm

theorem quadratic_embedding_trace (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (z : QuadraticAlgebra ℤ A B) :
    σ z + σ (star z) = (z.trace : ℝ) := by
  have h := congrArg σ (QuadraticAlgebra.algebraMap_trace_eq_add_star z)
  change σ (z.trace : QuadraticAlgebra ℤ A B) = σ (z + star z) at h
  simpa only [map_add, map_intCast] using h.symm

/-- The gap follows from the actual integer norm and trace in the quadratic algebra. -/
theorem quadratic_norm_one_gap (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (z : QuadraticAlgebra ℤ A B) (hn : z.norm = 1) (hz : 1 < σ z) :
    2 ≤ σ z := by
  apply two_le_of_integral_trace hz (v := σ (star z)) (t := z.trace)
  · simpa only [hn, Int.cast_one] using quadratic_embedding_norm σ z
  · exact quadratic_embedding_trace σ z

/-- Equal nonzero norms force the unit relating associated generators to have norm one. -/
theorem associated_same_norm_unit {x y : QuadraticAlgebra ℤ A B}
    (hxy : Associated x y) (hn : x.norm = y.norm) (hx : x.norm ≠ 0) :
    ∃ u : (QuadraticAlgebra ℤ A B)ˣ, x * u = y ∧ (u : QuadraticAlgebra ℤ A B).norm = 1 := by
  obtain ⟨u, hu⟩ := hxy
  refine ⟨u, hu, ?_⟩
  apply mul_left_cancel₀ hx
  rw [mul_one, ← map_mul, hu, hn]

/-- Ordered positive embeddings of distinct associated generators are separated by factor two. -/
theorem associated_embedding_gap (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    {x y : QuadraticAlgebra ℤ A B} (hxy : Associated x y)
    (hn : x.norm = y.norm) (hn0 : x.norm ≠ 0)
    (hx : 0 < σ x) (hlt : σ x < σ y) : 2 * σ x ≤ σ y := by
  obtain ⟨u, hu, hun⟩ := associated_same_norm_unit hxy hn hn0
  have he : σ x * σ (u : QuadraticAlgebra ℤ A B) = σ y := by
    rw [← map_mul, hu]
  have hu1 : 1 < σ (u : QuadraticAlgebra ℤ A B) := by nlinarith
  have hgap := quadratic_norm_one_gap σ (u : QuadraticAlgebra ℤ A B) hun hu1
  nlinarith

/-- Explicit packing bound for a finite subset of a real interval. -/
theorem card_le_of_real_separation {α : Type*} (s : Finset α) (f : α → ℝ)
    {L U δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ x ∈ s, L ≤ f x) (hu : ∀ x ∈ s, f x ≤ U)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |f x - f y|) :
    s.card ≤ ⌊(U - L) / δ⌋₊ + 1 := by
  classical
  let bin (x : α) : ℕ := ⌊(f x - L) / δ⌋₊
  have hbin_bounds (x : α) (hx : x ∈ s) :
      (bin x : ℝ) * δ ≤ f x - L ∧ f x - L < ((bin x : ℝ) + 1) * δ := by
    have h0 : 0 ≤ (f x - L) / δ := div_nonneg (sub_nonneg.mpr (hl x hx)) hδ.le
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le h0) hδ.le
    have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((f x - L) / δ)) hδ
    simp only [div_mul_cancel₀ _ hδ.ne'] at h1 h2
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn bin s := by
    intro x hx y hy heq
    by_contra hne
    have hx' := hbin_bounds x hx
    have hy' := hbin_bounds y hy
    have habs : |f x - f y| < δ := by
      rw [abs_lt]
      rw [heq] at hx'
      constructor <;> linarith
    exact (not_lt_of_ge (hsep x hx y hy hne)) habs
  have hmaps : Set.MapsTo bin s (Finset.range (⌊(U - L) / δ⌋₊ + 1)) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_range]
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hu x hx) L) hδ.le
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn bin hmaps hinj

/-- Each positive embedding in one association class contributes one logarithmic bin. -/
theorem card_associated_positive (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (hσ : Function.Injective σ) (s : Finset (QuadraticAlgebra ℤ A B))
    {n : ℤ} (hn : n ≠ 0) {L U : ℝ} (hL : 0 < L)
    (hnorm : ∀ x ∈ s, x.norm = n)
    (hassoc : ∀ x ∈ s, ∀ y ∈ s, Associated x y)
    (hl : ∀ x ∈ s, L ≤ σ x) (hu : ∀ x ∈ s, σ x ≤ U) :
    s.card ≤ ⌊(Real.log U - Real.log L) / Real.log 2⌋₊ + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply card_le_of_real_separation s (fun x => Real.log (σ x)) hlog2
  · intro x hx
    exact Real.log_le_log hL (hl x hx)
  · intro x hx
    exact Real.log_le_log (lt_of_lt_of_le hL (hl x hx)) (hu x hx)
  · intro x hx y hy hne
    have hxpos := lt_of_lt_of_le hL (hl x hx)
    have hypos := lt_of_lt_of_le hL (hl y hy)
    have hnxy : x.norm = y.norm := (hnorm x hx).trans (hnorm y hy).symm
    have hx0 : x.norm ≠ 0 := by rw [hnorm x hx]; exact hn
    have hy0 : y.norm ≠ 0 := by rw [hnorm y hy]; exact hn
    have hemb : σ x ≠ σ y := fun h => hne (hσ h)
    rcases lt_or_gt_of_ne hemb with hlt | hlt
    · have hgap := associated_embedding_gap σ (hassoc x hx y hy) hnxy hx0 hxpos hlt
      have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hxpos) hgap
      rw [Real.log_mul (by norm_num) hxpos.ne'] at hlog
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxpos hlt.le))]
      linarith
    · have hgap := associated_embedding_gap σ (hassoc y hy x hx) hnxy.symm hy0 hypos hlt
      have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hypos) hgap
      rw [Real.log_mul (by norm_num) hypos.ne'] at hlog
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hypos hlt.le))]
      linarith

theorem quadratic_associated_neg {x y : QuadraticAlgebra ℤ A B}
    (hxy : Associated x y) : Associated (-x) (-y) := by
  obtain ⟨u, hu⟩ := hxy
  refine ⟨u, ?_⟩
  rw [neg_mul, hu]

/-- Both signs of the first embedding cost at most a factor two. -/
theorem card_associated_abs (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (hσ : Function.Injective σ) (s : Finset (QuadraticAlgebra ℤ A B))
    {n : ℤ} (hn : n ≠ 0) {L U : ℝ} (hL : 0 < L)
    (hnorm : ∀ x ∈ s, x.norm = n)
    (hassoc : ∀ x ∈ s, ∀ y ∈ s, Associated x y)
    (hl : ∀ x ∈ s, L ≤ |σ x|) (hu : ∀ x ∈ s, |σ x| ≤ U) :
    s.card ≤ 2 * (⌊(Real.log U - Real.log L) / Real.log 2⌋₊ + 1) := by
  classical
  let p := s.filter (fun x => 0 < σ x)
  let m := s.filter (fun x => ¬ 0 < σ x)
  have hp := card_associated_positive σ hσ p hn hL
    (fun x hx => hnorm x (Finset.mem_filter.mp hx).1)
    (fun x hx y hy => hassoc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    (fun x hx => by
      obtain ⟨hs, hxpos⟩ := Finset.mem_filter.mp hx
      simpa only [abs_of_pos hxpos] using hl x hs)
    (fun x hx => by
      obtain ⟨hs, hxpos⟩ := Finset.mem_filter.mp hx
      simpa only [abs_of_pos hxpos] using hu x hs)
  have hm := card_associated_positive σ hσ (m.image Neg.neg) hn hL
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simpa only [QuadraticAlgebra.norm_neg] using hnorm y (Finset.mem_filter.mp hy).1)
    (by
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact quadratic_associated_neg
        (hassoc x' (Finset.mem_filter.mp hx').1 y' (Finset.mem_filter.mp hy').1))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hs, hy⟩ := Finset.mem_filter.mp hy
      simpa only [map_neg, abs_of_nonpos (not_lt.mp hy)] using hl y hs)
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hs, hy⟩ := Finset.mem_filter.mp hy
      simpa only [map_neg, abs_of_nonpos (not_lt.mp hy)] using hu y hs)
  rw [Finset.card_image_of_injective _ neg_injective] at hm
  have hsum : p.card + m.card = s.card := Finset.card_filter_add_card_filter_not _
  omega

/-- The counting bound applies to actual generators of a fixed principal ideal. -/
theorem card_principal_generators [IsDomain (QuadraticAlgebra ℤ A B)]
    (σ : QuadraticAlgebra ℤ A B →+* ℝ) (hσ : Function.Injective σ)
    (s : Finset (QuadraticAlgebra ℤ A B)) (I : Ideal (QuadraticAlgebra ℤ A B))
    {n : ℤ} (hn : n ≠ 0) {L U : ℝ} (hL : 0 < L)
    (hnorm : ∀ x ∈ s, x.norm = n)
    (hideal : ∀ x ∈ s, Ideal.span {x} = I)
    (hl : ∀ x ∈ s, L ≤ |σ x|) (hu : ∀ x ∈ s, |σ x| ≤ U) :
    s.card ≤ 2 * (⌊(Real.log U - Real.log L) / Real.log 2⌋₊ + 1) := by
  apply card_associated_abs σ hσ s hn hL hnorm _ hl hu
  intro x hx y hy
  exact Ideal.span_singleton_eq_span_singleton.mp ((hideal x hx).trans (hideal y hy).symm)

/-- Evaluation at a real root of the defining integral quadratic polynomial. -/
noncomputable def quadraticRealEmbedding (θ : ℝ) (hθ : θ * θ = (A : ℝ) + (B : ℝ) * θ) :
    QuadraticAlgebra ℤ A B →+* ℝ :=
  (QuadraticAlgebra.lift ⟨θ, by simpa only [zsmul_eq_mul, mul_one] using hθ⟩).toRingHom

theorem quadraticRealEmbedding_apply (θ : ℝ) (hθ : θ * θ = (A : ℝ) + (B : ℝ) * θ)
    (z : QuadraticAlgebra ℤ A B) :
    quadraticRealEmbedding θ hθ z = (z.re : ℝ) + (z.im : ℝ) * θ := by
  simp [quadraticRealEmbedding, QuadraticAlgebra.lift, zsmul_eq_mul]

theorem quadraticRealEmbedding_injective (θ : ℝ)
    (hθ : θ * θ = (A : ℝ) + (B : ℝ) * θ) (hirr : Irrational θ) :
    Function.Injective (quadraticRealEmbedding θ hθ) := by
  intro x y hxy
  rw [quadraticRealEmbedding_apply, quadraticRealEmbedding_apply] at hxy
  have him : x.im = y.im := by
    by_contra hne
    have hi := hirr.intCast_mul (sub_ne_zero.mpr hne)
    have hc : ((x.im - y.im : ℤ) : ℝ) * θ = ((y.re - x.re : ℤ) : ℝ) := by
      push_cast
      linarith
    exact hi.ne_int (y.re - x.re) hc
  have hre : x.re = y.re := by
    rw [him] at hxy
    exact_mod_cast (show (x.re : ℝ) = (y.re : ℝ) by linarith)
  exact QuadraticAlgebra.ext hre him

end EllipticFirstMoment
