import EllipticFirstMoment.QuadraticIdealCounting
import EllipticFirstMoment.QuadraticSplitEquation
import EllipticFirstMoment.NormEquationGrowth

namespace EllipticFirstMoment

theorem tail_ideal_image_card_le {A B : ℤ} [IsDedekindDomain (QuadraticAlgebra ℤ A B)]
    (w : QuadraticAlgebra ℤ A B) {a ell : ℤ} (ha : a ≠ 0)
    (ht : w.trace = 0) (hn : w.norm = -3 * ell) (s : Finset (ℤ × ℤ))
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) :
    (s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2})).card ≤
      (108 * a.natAbs ^ 3).divisors.card ^ 2 := by
  classical
  have hN : -108 * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  have hI : Ideal.span {((-108 * a ^ 3 : ℤ) : QuadraticAlgebra ℤ A B)} ≠ 0 := by
    change Ideal.span {((-108 * a ^ 3 : ℤ) : QuadraticAlgebra ℤ A B)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.cast_ne_zero.mpr hN
  have hsub : s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2}) ⊆
      idealDivisors (Ideal.span {((-108 * a ^ 3 : ℤ) : QuadraticAlgebra ℤ A B)}) hI := by
    intro I hI'
    obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hI'
    exact (mem_idealDivisors hI).mpr (tail_principal_ideal_dvd w ht hn (hF bq hbq))
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ = idealDivisorCount (Ideal.span {((-108 * a ^ 3 : ℤ) : QuadraticAlgebra ℤ A B)}) :=
      idealDivisors_card _ hI
    _ ≤ (-108 * a ^ 3).natAbs.divisors.card ^ 2 :=
      quadratic_idealDivisorCount_intCast_le _ hN
    _ = _ := by simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num

/-- Uniform finite counting for the actual norm equation, before converting divisors to small powers. -/
theorem card_tail_pairs_divisor_log {a ell : ℤ} (ha0 : a ≠ 0) (hs : Squarefree ell)
    (s : Finset (ℤ × ℤ)) {H : ℝ} (hH : 0 < H) (ha : (a : ℝ) ^ 3 ≤ H ^ 2)
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2)
    (hb : ∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H) :
    s.card ≤ (108 * a.natAbs ^ 3).divisors.card ^ 2 * normEquationLogFactor H := by
  classical
  by_cases hell3 : ell = 3
  · subst ell
    have hsplit := card_tail_pairs_split ha0 s hF
    have hn : 108 * a.natAbs ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr ha0))
    have htau : 1 ≤ (108 * a.natAbs ^ 3).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
    have htau2 : (108 * a.natAbs ^ 3).divisors.card ≤ (108 * a.natAbs ^ 3).divisors.card ^ 2 := by
      nlinarith
    have hfactor : 2 ≤ normEquationLogFactor H := by unfold normEquationLogFactor; omega
    have hbound := hsplit.trans (Nat.mul_le_mul hfactor htau2)
    rw [Nat.mul_comm (normEquationLogFactor H)] at hbound
    exact hbound
  · have hns : ¬ IsSquare (3 * ell) :=
      fun h => hell3 ((squarefree_three_mul_isSquare_iff hs).mp h)
    obtain ⟨A, B, w, hfund, hdisc, ht, hn, hi⟩ := exists_maximal_quadratic_root (3 * ell) hns
    let : IsDedekindDomain (QuadraticAlgebra ℤ A B) := maximal_quadratic_isDedekindDomain hfund hdisc
    have hn' : w.norm = -3 * ell := by simpa only [neg_mul] using hn
    have himage := tail_ideal_image_card_le w ha0 ht hn' s hF
    have hsign := quadratic_discriminant_sign_of_trace_zero w hi ht hn
    rcases lt_or_gt_of_ne hs.ne_zero with hell | hell
    · have hnegative : B ^ 2 + 4 * A < 0 := hsign.2.mpr (by omega)
      have hcount := card_tail_pairs_imaginary_le_ideal_image hnegative w hi ha0 ht hn' s hF
      have hfactor : 10 ≤ normEquationLogFactor H := by unfold normEquationLogFactor; omega
      exact hcount.trans (Nat.mul_le_mul himage hfactor)
    · obtain ⟨σ, hσ⟩ := exists_quadratic_real_embedding (hsign.1.mpr (by omega)) hdisc
      have hcount := card_tail_pairs_real_le_ideal_image σ hσ w hi ha0 ht hn' s hH ha hF hb
      have hfactor : 2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1) ≤
          normEquationLogFactor H := by unfold normEquationLogFactor; omega
      exact hcount.trans (Nat.mul_le_mul himage hfactor)

/-- The constant is chosen before the height, `a`, the square class, and the finite solution set. -/
theorem tail_norm_equation_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ a ell : ℤ, a ≠ 0 → Squarefree ell →
      |(a : ℝ)| ^ 3 ≤ H ^ 2 → ∀ s : Finset (ℤ × ℤ),
      (∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) →
      (∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H) → (s.card : ℝ) ≤ C * H ^ η := by
  obtain ⟨C, hC, hgrowth⟩ := divisors_square_logFactor_subpolynomial hη
  refine ⟨C, hC, ?_⟩
  intro H hH a ell ha0 hs ha s hF hb
  have ha' : (a : ℝ) ^ 3 ≤ H ^ 2 := by
    have habs : (a : ℝ) ^ 3 ≤ |(a : ℝ)| ^ 3 := by
      calc
        (a : ℝ) ^ 3 ≤ |(a : ℝ) ^ 3| := le_abs_self _
        _ = |(a : ℝ)| ^ 3 := abs_pow _ _
    exact habs.trans ha
  have hcount := card_tail_pairs_divisor_log ha0 hs s (by linarith) ha' hF hb
  have hn : 0 < 108 * a.natAbs ^ 3 :=
    Nat.mul_pos (by norm_num) (pow_pos (Int.natAbs_pos.mpr ha0) _)
  have hsize : ((108 * a.natAbs ^ 3 : ℕ) : ℝ) ≤ 108 * H ^ 2 := by
    have habs : (a.natAbs : ℝ) = |(a : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, habs]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have hc : (s.card : ℝ) ≤ ((108 * a.natAbs ^ 3).divisors.card : ℝ) ^ 2 *
      (normEquationLogFactor H : ℝ) := by exact_mod_cast hcount
  exact hc.trans (hgrowth H hH _ hn hsize)

/-- The paper's height variable: a uniform `Y^η` bound for each fixed nonzero `a`
and signed squarefree `ell`, with the actual norm equation and coefficient box. -/
theorem tail_norm_equation_height {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ a ell : ℤ, a ≠ 0 → Squarefree ell →
      |(a : ℝ)| ^ 3 ≤ Y → ∀ s : Finset (ℤ × ℤ),
      (∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) →
      (∀ bq ∈ s, |(bq.1 : ℝ)| ≤ Real.sqrt Y) → (s.card : ℝ) ≤ C * Y ^ η := by
  obtain ⟨C, hC, hbound⟩ := tail_norm_equation_subpolynomial (show 0 < 2 * η by positivity)
  refine ⟨C, hC, ?_⟩
  intro Y hY a ell ha0 hs ha s hF hb
  have hY0 : 0 ≤ Y := by linarith
  have hH : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY
  have hsq : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hY0
  have h := hbound (Real.sqrt Y) hH a ell ha0 hs (by rwa [hsq]) s hF hb
  have hpow : (Real.sqrt Y) ^ (2 * η) = Y ^ η := by
    rw [show (2 : ℝ) * η = (2 : ℕ) * η by norm_num,
      Real.rpow_natCast_mul (Real.sqrt_nonneg Y) 2 η, hsq]
  rwa [hpow] at h

end EllipticFirstMoment
