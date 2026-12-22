import EllipticFirstMoment.QuadraticExactNormIdeals
import EllipticFirstMoment.QuadraticNormCount

set_option autoImplicit false

/-!
# The sharp divisor factor in the actual norm equation

This module connects the proved prescribed-norm ideal count to the proved
real, imaginary and split unit-orbit counts. No norm-equation estimate is
an external input. The single divisor factor is retained for subsequent
classical divisor averaging. Awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

theorem log_card_tail_pairs_divisor_log {a ell : ℤ} (ha0 : a ≠ 0)
    (hs : Squarefree ell) (s : Finset (ℤ × ℤ)) {H : ℝ} (hH : 0 < H)
    (ha : (a : ℝ) ^ 3 ≤ H ^ 2)
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2)
    (hb : ∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H) :
    s.card ≤ (108 * a.natAbs ^ 3).divisors.card * normEquationLogFactor H := by
  classical
  by_cases hell3 : ell = 3
  · subst ell
    have hsplit := card_tail_pairs_split ha0 s hF
    have hfactor : 2 ≤ normEquationLogFactor H := by
      unfold normEquationLogFactor
      omega
    have hbound :=
      hsplit.trans (Nat.mul_le_mul_right (108 * a.natAbs ^ 3).divisors.card hfactor)
    rw [Nat.mul_comm (normEquationLogFactor H)] at hbound
    exact hbound
  · have hns : ¬ IsSquare (3 * ell) :=
      fun h => hell3 ((squarefree_three_mul_isSquare_iff hs).mp h)
    obtain ⟨A, B, w, hfund, hdisc, ht, hn, hi⟩ :=
      exists_maximal_quadratic_root (3 * ell) hns
    let : IsDedekindDomain (QuadraticAlgebra ℤ A B) :=
      maximal_quadratic_isDedekindDomain hfund hdisc
    have hn' : w.norm = -3 * ell := by simpa only [neg_mul] using hn
    have himage := tail_ideal_image_card_le_sharp w ha0 ht hn' s hF
    have hsign := quadratic_discriminant_sign_of_trace_zero w hi ht hn
    rcases lt_or_gt_of_ne hs.ne_zero with hell | hell
    · have hnegative : B ^ 2 + 4 * A < 0 := hsign.2.mpr (by omega)
      have hcount :=
        card_tail_pairs_imaginary_le_ideal_image hnegative w hi ha0 ht hn' s hF
      have hfactor : 10 ≤ normEquationLogFactor H := by
        unfold normEquationLogFactor
        omega
      exact hcount.trans (Nat.mul_le_mul himage hfactor)
    · obtain ⟨σ, hσ⟩ := exists_quadratic_real_embedding
        (hsign.1.mpr (by omega)) hdisc
      have hcount :=
        card_tail_pairs_real_le_ideal_image σ hσ w hi ha0 ht hn' s hH ha hF hb
      have hfactor : 2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1) ≤
          normEquationLogFactor H := by
        unfold normEquationLogFactor
        omega
      exact hcount.trans (Nat.mul_le_mul himage hfactor)

/-- The constant is uniform in the signed square class and in the
coefficient `a`. This is the actual norm equation, with a single `tau`. -/
theorem log_tail_norm_equation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ a ell : ℤ,
      a ≠ 0 → Squarefree ell → |(a : ℝ)| ^ 3 ≤ H ^ 2 →
      ∀ s : Finset (ℤ × ℤ),
      (∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) →
      (∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H) →
      (s.card : ℝ) ≤ C * (108 * a.natAbs ^ 3).divisors.card * (1 + Real.log H) := by
  let C : ℝ := 12 + 4 * (Real.log 57 + 1) / Real.log 2
  have hC : 0 < C := by
    have hlog57 : 0 ≤ Real.log 57 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro H hH a ell ha0 hs ha s hF hb
  have ha' : (a : ℝ) ^ 3 ≤ H ^ 2 :=
    (show (a : ℝ) ^ 3 ≤ |(a : ℝ)| ^ 3 by
      calc
        (a : ℝ) ^ 3 ≤ |(a : ℝ) ^ 3| := le_abs_self _
        _ = |(a : ℝ)| ^ 3 := abs_pow _ _).trans ha
  have hc : (s.card : ℝ) ≤
      ((108 * a.natAbs ^ 3).divisors.card : ℝ) * normEquationLogFactor H := by
    exact_mod_cast log_card_tail_pairs_divisor_log ha0 hs s (by linarith) ha' hF hb
  have hbound := hc.trans
    (mul_le_mul_of_nonneg_left (normEquationLogFactor_le hH)
      (Nat.cast_nonneg (108 * a.natAbs ^ 3).divisors.card))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound

#print axioms log_card_tail_pairs_divisor_log
#print axioms log_tail_norm_equation_bound

end EllipticFirstMoment
