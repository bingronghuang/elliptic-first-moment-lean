import EllipticFirstMoment.RawTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! The logarithmic prime-twist multiplicity for actual short models.
The square divisor and the injectivity at fixed scaling are proved here.
No multiplicity estimate is an external input. Awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem prime_square_divisor_card_log_bound (P : Finset ℕ) {n : ℕ}
    (hn : 0 < n) (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p ^ 2 ∣ n)
    {D : ℝ} (hD : 1 < D) (hDP : ∀ p ∈ P, D ≤ (p : ℝ)) :
    (P.card : ℝ) ≤ Real.log n / (2 * Real.log D) := by
  have hprod : (∏ p ∈ P, p ^ 2) ∣ n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq).pow_left 2).pow_right 2)
    · exact hdiv
  have hprod0 : 0 < ∏ p ∈ P, (p : ℝ) ^ 2 :=
    Finset.prod_pos (fun p hp => sq_pos_of_pos (Nat.cast_pos.mpr (hP p hp).pos))
  have hprodle : (∏ p ∈ P, (p : ℝ) ^ 2) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn hprod
  have hlogle := Real.log_le_log hprod0 hprodle
  rw [Real.log_prod (fun p hp => (sq_pos_of_pos (Nat.cast_pos.mpr (hP p hp).pos)).ne')] at hlogle
  have hsum : (P.card : ℝ) * (2 * Real.log D) ≤
      ∑ p ∈ P, Real.log ((p : ℝ) ^ 2) := by
    calc
      _ = ∑ _p ∈ P, 2 * Real.log D := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hp => by
        rw [Real.log_pow]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith : 0 < D) (hDP p hp)) (by norm_num))
  exact (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos hD))).mpr (hsum.trans hlogle)

namespace ShortModel

theorem twistingPrime_sq_dvd_output (E F : ShortModel) (d : ℕ)
    (h : E.twist d = F) : d ^ 2 ∣ F.a.natAbs := by
  apply Int.natCast_dvd.mp
  rw [← h]
  change ((d ^ 2 : ℕ) : ℤ) ∣ (d : ℤ) ^ 2 * E.a
  rw [Nat.cast_pow]
  exact dvd_mul_right _ _

noncomputable def primeTwistCandidatesFrom (F : ShortModel) (D : ℝ) : Finset ℕ :=
  F.primeTwistCandidates.filter (fun d => D ≤ (d : ℝ))

theorem card_primeTwistCandidatesFrom_le (F : ShortModel) (ha : F.a ≠ 0)
    {D : ℝ} (hD : 1 < D) :
    (F.primeTwistCandidatesFrom D).card ≤ Real.log F.a.natAbs / (2 * Real.log D) := by
  apply prime_square_divisor_card_log_bound _ (Int.natAbs_pos.mpr ha)
  · intro p hp
    exact ((F.mem_primeTwistCandidates_iff ha p).mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨E, hE⟩ := ((F.mem_primeTwistCandidates_iff ha p).mp (Finset.mem_filter.mp hp).1).2
    exact E.twistingPrime_sq_dvd_output F p hE
  · exact hD
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end ShortModel

namespace RawTwistInput

theorem fixed_scale_fiber_card_log_le (s : Finset RawTwistInput) (F : ShortModel)
    (ha : F.a ≠ 0) (v : ℕ) {D : ℝ} (hD : 1 < D)
    (hd : ∀ x ∈ s, x.2.Prime) (hDP : ∀ x ∈ s, D ≤ (x.2 : ℝ)) :
    ((s.filter (fun x => x.output = F ∧ x.representation.v = v)).card : ℝ) ≤
      Real.log F.a.natAbs / (2 * Real.log D) := by
  have hcard : (s.filter (fun x => x.output = F ∧ x.representation.v = v)).card ≤
      (F.primeTwistCandidatesFrom D).card := by
    apply Finset.card_le_card_of_injOn (fun x : RawTwistInput => x.2)
    · intro x hx
      obtain ⟨hxs, hxo, hxv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨(F.mem_primeTwistCandidates_iff ha x.2).mpr ⟨hd x hxs, x.representation.model, hxo⟩,
          hDP x hxs⟩
    · intro x hx y hy hxy
      change x.2 = y.2 at hxy
      obtain ⟨hxs, hxo, hxv⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyo, hyv⟩ := Finset.mem_filter.mp hy
      apply representation_injective
      apply TwistRepresentation.ext hxy (hxv.trans hyv.symm)
      apply ShortModel.twist_injective x.2 (by exact_mod_cast (hd x hxs).ne_zero)
      change x.representation.model.twist x.2 = F at hxo
      change y.representation.model.twist y.2 = F at hyo
      rw [← hxy] at hyo
      exact hxo.trans hyo.symm
  exact (Nat.cast_le.mpr hcard).trans (F.card_primeTwistCandidatesFrom_le ha hD)

/-- The deletion weight is summed over scales; it is not replaced by its
maximum. This retains the linear mean required by the revised transfer. -/
theorem weighted_fiber_log_le (s : Finset RawTwistInput) (F : ShortModel)
    (ha : F.a ≠ 0) (V : ℕ) (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v)
    {D : ℝ} (hD : 1 < D) (hd : ∀ x ∈ s, x.2.Prime)
    (hDP : ∀ x ∈ s, D ≤ (x.2 : ℝ))
    (hv : ∀ x ∈ s, x.representation.v ≤ V) :
    (∑ x ∈ s.filter (fun x => x.output = F), f x.representation.v) ≤
      (Real.log F.a.natAbs / (2 * Real.log D)) * ∑ v ∈ Finset.Icc 1 V, f v := by
  let t := s.filter (fun x => x.output = F)
  have hmap (x : RawTwistInput) (hx : x ∈ t) : x.representation.v ∈ Finset.Icc 1 V :=
    Finset.mem_Icc.mpr
      ⟨ShortModel.primitiveScale_pos x.1, hv x (Finset.mem_filter.mp hx).1⟩
  rw [sum_comp_eq_sum_fiber_card t (Finset.Icc 1 V) (fun x => x.representation.v) f hmap,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (hf v)
  have hc := fixed_scale_fiber_card_log_le s F ha v hD hd hDP
  simpa only [t, Finset.filter_filter] using hc

end RawTwistInput

#print axioms prime_square_divisor_card_log_bound
#print axioms ShortModel.twistingPrime_sq_dvd_output
#print axioms ShortModel.card_primeTwistCandidatesFrom_le
#print axioms RawTwistInput.fixed_scale_fiber_card_log_le
#print axioms RawTwistInput.weighted_fiber_log_le

end EllipticFirstMoment
