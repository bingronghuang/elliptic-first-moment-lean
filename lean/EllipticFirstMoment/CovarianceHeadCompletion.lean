import EllipticFirstMoment.CovarianceCompletePolynomial
import EllipticFirstMoment.PeriodicPoissonTwo
import EllipticFirstMoment.PolynomialHeadAverage

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Actual small-period completion in the powerful covariance branch

If the squarefree part of mn divides ell, every remaining coefficient
prime is in ell or in rad(powerfulPart(mn)). The original model-pair
factor, including its signed discriminant character and common-prime
indicator, therefore has period c0*lcm(ell,rad(powerfulPart(mn))).

Poisson completion below is for that actual function and that exact
period. The nonzero Fourier modes give c/A+c/B+c^2/(AB), by the already
proved integer kernel estimate. The model-independent complex pair
weight is retained in the final statement. Only ordinary two-dimensional
Poisson and Hasse are upstream inputs. Summing the divisor-weighted
powerful allocations and the remaining-squarefree branch are not proved
here. Source awaiting root-controlled compilation and axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def covarianceHeadPeriod (ell s : ℕ) : ℕ :=
  covarianceSmallModulus * ell.lcm (∏ p ∈ s.primeFactors, p)

theorem covarianceHeadPeriod_pos {ell : ℕ} (hell : 0 < ell) (s : ℕ) :
    0 < covarianceHeadPeriod ell s := by
  apply Nat.mul_pos (NeZero.pos covarianceSmallModulus)
  apply Nat.pos_of_ne_zero
  exact Nat.lcm_ne_zero hell.ne' (Finset.prod_ne_zero_iff.mpr
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))

theorem covarianceHeadPeriod_le {ell s : ℕ} (hell : 0 < ell) (hs : 0 < s) :
    covarianceHeadPeriod ell s ≤ covarianceSmallModulus * (ell * s) := by
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd (mul_pos hell hs)
  exact Nat.lcm_dvd (dvd_mul_right ell s)
    ((Nat.prod_primeFactors_dvd s).trans (dvd_mul_left s ell))

private theorem covariance_head_high_prime_dvd {m n ell p : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hp3 : 3 < p)
    (hhead : squarefreePart (m * n) ∣ ell) (hpmn : p ∣ m * n) :
    p ∣ ell.lcm (∏ q ∈ (powerfulPart (m * n)).primeFactors, q) := by
  have hmn : 0 < m * n := Nat.pos_of_ne_zero (mul_ne_zero hm hn)
  have hdecomp := powerful_index_decomposition hmn
  rw [← hdecomp] at hpmn
  rcases hp.dvd_mul.mp hpmn with hks | hr
  · rcases hp.dvd_mul.mp hks with hk | hs
    · rcases smallPrimePart_support hmn hp hk with h2 | h3 <;> omega
    · exact (Finset.dvd_prod_of_mem (fun q : ℕ => q)
        (Nat.mem_primeFactors.mpr ⟨hp, hs, (powerfulPart_pos (m * n)).ne'⟩)).trans
          (Nat.dvd_lcm_right _ _)
  · exact (hr.trans hhead).trans (Nat.dvd_lcm_left _ _)

theorem covariance_head_local_period_dvd {m n q g ell : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell)
    (i : Option ↥(covarianceIndexPrimeSupport m n q g)) :
    covarianceCRTModulus (covarianceIndexPrimeSupport m n q g) i ∣
      covarianceHeadPeriod ell (powerfulPart (m * n)) := by
  cases i with
  | none => exact dvd_mul_right _ _
  | some p =>
    have hp := covarianceIndexPrimeSupport_prime m n q g p.val p.property
    have hp3 := covarianceIndexPrimeSupport_gt_three m n q g p.val p.property
    have hu := (Finset.mem_filter.mp p.property).1
    simp only [Finset.mem_union] at hu
    have hd : p.val ∣ ell.lcm (∏ r ∈ (powerfulPart (m * n)).primeFactors, r) := by
      rcases hu with (hpm | hpn) | (hpq | hpg)
      · exact covariance_head_high_prime_dvd hm hn hp hp3 hhead
          (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hpm) n)
      · exact covariance_head_high_prime_dvd hm hn hp hp3 hhead
          (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) m)
      · exact ((Nat.dvd_of_mem_primeFactors hpq).trans hqell).trans
          (Nat.dvd_lcm_left _ _)
      · exact ((Nat.dvd_of_mem_primeFactors hpg).trans hgell).trans
          (Nat.dvd_lcm_left _ _)
    exact hd.trans (dvd_mul_left _ _)

/-- The required small period is proved for the original integer-model
factor; no periodicity hypothesis is supplied by the caller. -/
theorem covarianceModelPairFactor_head_congr {m n q g ell : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD covarianceHeadPeriod ell (powerfulPart (m * n))])
    (hb : b ≡ b' [ZMOD covarianceHeadPeriod ell (powerfulPart (m * n))]) :
    covarianceModelPairFactor a b m n q g = covarianceModelPairFactor a' b' m n q g := by
  let S := covarianceIndexPrimeSupport m n q g
  have hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S := by
    intro p hpm hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_left _ hpm), hp3⟩
  have hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S := by
    intro p hpn hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_right _ hpn), hp3⟩
  have hqS : q.primeFactors ⊆ S := by
    intro p hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_left _ hpq), hq3 p hpq⟩
  have hgS : g.primeFactors ⊆ S := by
    intro p hpg
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_right _ hpg), hg3 p hpg⟩
  have hlocal (x y : ℤ) := covariance_actual_local_product x y hm hn hq hg S
    (covarianceIndexPrimeSupport_prime m n q g)
    (covarianceIndexPrimeSupport_gt_three m n q g) hmS hnS hqS hgS
  simp only [covarianceModelPairFactor, hlocal]
  apply Finset.prod_congr rfl
  intro i _
  have hd : (covarianceCRTModulus S i : ℤ) ∣
      (covarianceHeadPeriod ell (powerfulPart (m * n)) : ℤ) := by
    exact_mod_cast covariance_head_local_period_dvd hm hn hqell hgell hhead i
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ha.of_dvd hd),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hb.of_dvd hd)]

noncomputable def covarianceHeadResidue (ell s m n q g : ℕ) :
    ZMod (covarianceHeadPeriod ell s) → ZMod (covarianceHeadPeriod ell s) → ℂ :=
  fun a b => (covarianceModelPairFactor a.val b.val m n q g : ℂ)

theorem covarianceHeadResidue_intCast {m n q g ell : ℕ}
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) (a b : ℤ) :
    covarianceHeadResidue ell (powerfulPart (m * n)) m n q g
      (a : ZMod (covarianceHeadPeriod ell (powerfulPart (m * n))))
      (b : ZMod (covarianceHeadPeriod ell (powerfulPart (m * n)))) =
        (covarianceModelPairFactor a b m n q g : ℂ) := by
  let c := covarianceHeadPeriod ell (powerfulPart (m * n))
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hell _).ne'⟩
  have hrep (x : ℤ) : ((x : ZMod c).val : ℤ) ≡ x [ZMOD c] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ c).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact congrArg (fun x : ℝ => (x : ℂ))
    (covarianceModelPairFactor_head_congr hm hn hq hg hq3 hg3 hqell hgell hhead
      (hrep a) (hrep b))

theorem covarianceModelPairFactor_abs_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (m n q g : ℕ) :
    |covarianceModelPairFactor a b m n q g| ≤
      (m.divisors.card : ℝ) * (n.divisors.card : ℝ) := by
  have hcoeff := mul_le_mul
    (formalCoefficient0_abs_le_divisors hH a b m)
    (formalCoefficient0_abs_le_divisors hH a b n) (abs_nonneg _) (by positivity)
  have hmask : |(if (-16 * (4 * a ^ 3 + 27 * b ^ 2)).gcd g = 1 then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have htwist := mul_le_mul
    (jacobiSym_real_abs_le_one (-16 * (4 * a ^ 3 + 27 * b ^ 2)) q)
    hmask (abs_nonneg _) zero_le_one
  simpa only [covarianceModelPairFactor, abs_mul, mul_one] using
    mul_le_mul hcoeff htwist (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)

private theorem covariance_fourier_norm_le {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) {C : ℝ} (hG : ∀ a b, ‖G a b‖ ≤ C)
    (u v : ZMod c) : ‖normalizedPeriodicFourier G u v‖ ≤ C := by
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  rw [normalizedPeriodicFourier, norm_div, norm_pow, Complex.norm_natCast]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  calc
    ‖periodicFourier G u v‖ ≤ ∑ a : ZMod c, ∑ b : ZMod c,
        ‖G a b * ZMod.stdAddChar (u * a + v * b)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _a : ZMod c, ∑ _b : ZMod c, C := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [norm_mul, AddChar.norm_apply, mul_one] using hG a b
    _ = C * (c : ℝ) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]; ring

private theorem covariance_periodic_completion_bound (poisson : StandardPoissonTwo)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (c : ℕ) [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ a b, ‖G a b‖ ≤ C) :
    ‖(∑' z : ℤ × ℤ, G (z.1 : ZMod c) (z.2 : ZMod c) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
      fourierTwo w 0 0 * normalizedPeriodicFourier G 0 0‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) * C *
          (2 * c / A + 2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B)) := by
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  let F := fourierTwoSchwartzCLM w
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) F
  let u : ℤ → ℝ := fun n => 1 / (1 + (A / c) * |(n : ℝ)|) ^ 2
  let v : ℤ → ℝ := fun n => 1 / (1 + (B / c) * |(n : ℝ)|) ^ 2
  let K : ℤ × ℤ → ℝ := fun h => u h.1 * v h.2
  let H : ℤ × ℤ → ℂ := fun h => fourierTwo w (A * h.1 / c) (B * h.2 / c) *
    normalizedPeriodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  obtain ⟨hu, huB⟩ := full_integer_kernel_summable_and_tsum_le (div_pos hA hc)
  obtain ⟨hv, hvB⟩ := full_integer_kernel_summable_and_tsum_le (div_pos hB hc)
  have hu0 (n : ℤ) : 0 ≤ u n := by dsimp [u]; positivity
  have hv0 (n : ℤ) : 0 ≤ v n := by dsimp [v]; positivity
  have hK : Summable K := hu.mul_of_nonneg hv hu0 hv0
  have hK0 (h : ℤ × ℤ) : 0 ≤ K h := mul_nonneg (hu0 _) (hv0 _)
  have hpoint (h : ℤ × ℤ) : ‖H h‖ ≤ (M * C) * K h := by
    have hF := schwartz_two_product_bound F (A * h.1 / c) (B * h.2 / c)
    have he (D : ℝ) (hD : 0 < D) (n : ℤ) :
        |D * (n : ℝ) / c| = (D / c) * |(n : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hD, abs_of_pos hc]
      ring
    simp only [F, fourierTwoSchwartzCLM_apply, he A hA, he B hB,
      show (2 : ℝ) ^ 4 = 16 by norm_num] at hF
    calc
      ‖H h‖ = ‖fourierTwo w (A * h.1 / c) (B * h.2 / c)‖ *
          ‖normalizedPeriodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)‖ := norm_mul _ _
      _ ≤ (M * K h) * C := mul_le_mul hF (covariance_fourier_norm_le G hG _ _)
          (norm_nonneg _) (mul_nonneg hM (hK0 h))
      _ = _ := by ring
  have hHnorm : Summable (fun h => ‖H h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hK.mul_left (M * C))
  have hH : Summable H := hHnorm.of_norm
  let K' : ℤ × ℤ → ℝ := fun h => if h = (0, 0) then 0 else K h
  let H' : ℤ × ℤ → ℂ := fun h => if h = (0, 0) then 0 else H h
  have hK'0 (h : ℤ × ℤ) : 0 ≤ K' h := by
    dsimp only [K']; split_ifs
    · exact le_refl 0
    · exact hK0 h
  have hK'le (h : ℤ × ℤ) : K' h ≤ K h := by
    dsimp only [K']; split_ifs
    · exact hK0 h
    · exact le_refl _
  have hK' : Summable K' := Summable.of_nonneg_of_le hK'0 hK'le hK
  have hpoint' (h : ℤ × ℤ) : ‖H' h‖ ≤ (M * C) * K' h := by
    by_cases hz : h = (0, 0)
    · simp only [H', K', if_pos hz, norm_zero, mul_zero, le_refl]
    · simpa only [H', K', if_neg hz] using hpoint h
  have hH'norm : Summable (fun h => ‖H' h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint' (hK'.mul_left (M * C))
  have hKzero : K (0, 0) = 1 := by simp [K, u, v]
  have hsplitK : (∑' h, K h) = 1 + ∑' h, K' h := by
    simpa only [hKzero] using hK.tsum_eq_add_tsum_ite (0, 0)
  have hKB : (∑' h, K h) ≤ (1 + 2 / (A / c)) * (1 + 2 / (B / c)) := by
    rw [← hu.tsum_mul_tsum hv hK]
    exact mul_le_mul huB hvB (tsum_nonneg hv0) (by positivity)
  have hK'B : (∑' h, K' h) ≤ 2 * c / A + 2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B) := by
    have halg : (1 + 2 / (A / c)) * (1 + 2 / (B / c)) =
        1 + (2 * c / A + 2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B)) := by
      field_simp [hA.ne', hB.ne', hc.ne'] <;> ring
    rw [hsplitK, halg] at hKB
    linarith
  have hpoisson :
      (∑' z : ℤ × ℤ, G (z.1 : ZMod c) (z.2 : ZMod c) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) = ∑' h, H h := by
    rw [schwartz_poisson_periodic_two poisson w A B hA hB c G]
    calc
      _ = (∑' h : ℤ × ℤ, fourierTwo w (A * h.1 / c) (B * h.2 / c) *
          periodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)) / (c : ℂ) ^ 2 := by
        have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
        have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
        have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne c)
        push_cast
        field_simp [hAc, hBc, hcc] <;> ring
      _ = ∑' h : ℤ × ℤ, (fourierTwo w (A * h.1 / c) (B * h.2 / c) *
          periodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)) / (c : ℂ) ^ 2 :=
        (tsum_div_const).symm
      _ = _ := tsum_congr (fun h => by dsimp [H, normalizedPeriodicFourier]; ring)
  have hzero : H (0, 0) = fourierTwo w 0 0 * normalizedPeriodicFourier G 0 0 := by
    simp only [H, Int.cast_zero, mul_zero, zero_div]
  have hsplitH : (∑' h, H h) = H (0, 0) + ∑' h, H' h :=
    hH.tsum_eq_add_tsum_ite (0, 0)
  rw [hpoisson, hsplitH, hzero, add_sub_cancel_left]
  calc
    ‖∑' h, H' h‖ ≤ ∑' h, ‖H' h‖ := norm_tsum_le_tsum_norm hH'norm
    _ ≤ ∑' h, (M * C) * K' h := hH'norm.tsum_le_tsum hpoint' (hK'.mul_left (M * C))
    _ = (M * C) * ∑' h, K' h := tsum_mul_left
    _ ≤ (M * C) * (2 * c / A + 2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B)) :=
      mul_le_mul_of_nonneg_left hK'B (mul_nonneg hM hC)

/-- The actual complete mean on the precise small period. -/
noncomputable def covarianceHeadCompleteMean (ell s m n q g : ℕ) : ℂ := by
  classical
  exact if h : 0 < covarianceHeadPeriod ell s then
    letI : NeZero (covarianceHeadPeriod ell s) := ⟨h.ne'⟩
    normalizedPeriodicFourier (covarianceHeadResidue ell s m n q g) 0 0
  else 0

theorem covarianceHeadCompleteMean_eq {ell : ℕ} (hell : 0 < ell)
    (s m n q g : ℕ) :
    covarianceHeadCompleteMean ell s m n q g =
      (letI : NeZero (covarianceHeadPeriod ell s) :=
        ⟨(covarianceHeadPeriod_pos hell s).ne'⟩
      (∑ a : ZMod (covarianceHeadPeriod ell s), ∑ b : ZMod (covarianceHeadPeriod ell s),
        (covarianceModelPairFactor a.val b.val m n q g : ℂ)) /
          (covarianceHeadPeriod ell s : ℂ) ^ 2) := by
  simp [covarianceHeadCompleteMean, covarianceHeadPeriod_pos hell s,
    normalizedPeriodicFourier, periodicFourier, covarianceHeadResidue]

/-- Completion of the genuine head factor with its actual divisor bound.
The error is normalized by AB, and the constant is independent of all
coefficient indices, twists, scales, and the chosen head period. -/
theorem covariance_head_completion_error (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {m n q g ell : ℕ}
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    ‖(∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 m n q g : ℂ) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
      fourierTwo w 0 0 * covarianceHeadCompleteMean ell (powerfulPart (m * n)) m n q g‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
          ((m.divisors.card : ℝ) * (n.divisors.card : ℝ)) *
          (2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / A +
            2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / B +
            4 * (covarianceHeadPeriod ell (powerfulPart (m * n)) : ℝ) ^ 2 / (A * B)) := by
  let c := covarianceHeadPeriod ell (powerfulPart (m * n))
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hell _).ne'⟩
  have hG (a b : ZMod c) :
      ‖covarianceHeadResidue ell (powerfulPart (m * n)) m n q g a b‖ ≤
        (m.divisors.card : ℝ) * (n.divisors.card : ℝ) := by
    simpa only [covarianceHeadResidue, Complex.norm_real, Real.norm_eq_abs] using
      covarianceModelPairFactor_abs_le hH a.val b.val m n q g
  have h := covariance_periodic_completion_bound poisson w hA hB c
    (covarianceHeadResidue ell (powerfulPart (m * n)) m n q g) (by positivity) hG
  simpa only [covarianceHeadResidue_intCast hell hm hn hq hg hq3 hg3 hqell hgell hhead,
    covarianceHeadCompleteMean, dif_pos (covarianceHeadPeriod_pos hell _)] using h

/-- Multiplication by the original common complex pair weight is exact
before taking norms. In particular the n^(-it) phases and both complex
coefficient families are retained; no real- or positive-coefficient
replacement enters this completion. -/
theorem covariance_weighted_head_completion_error (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (β b : ℕ → ℂ) (d₁ d₂ : ℕ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {m n q g ell : ℕ}
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    ‖covarianceComplexPairWeight β b d₁ d₂ m n *
      ((∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 m n q g : ℂ) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
        fourierTwo w 0 0 * covarianceHeadCompleteMean ell (powerfulPart (m * n)) m n q g)‖ ≤
      ‖covarianceComplexPairWeight β b d₁ d₂ m n‖ *
        ((16 * ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
            ((m.divisors.card : ℝ) * (n.divisors.card : ℝ)) *
            (2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / A +
              2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / B +
              4 * (covarianceHeadPeriod ell (powerfulPart (m * n)) : ℝ) ^ 2 / (A * B))) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (covariance_head_completion_error poisson hH w hA hB hell hm hn hq hg hq3 hg3
      hqell hgell hhead) (norm_nonneg _)

#print axioms covarianceHeadPeriod
#print axioms covarianceHeadPeriod_pos
#print axioms covarianceHeadPeriod_le
#print axioms covariance_head_local_period_dvd
#print axioms covarianceModelPairFactor_head_congr
#print axioms covarianceHeadResidue
#print axioms covarianceHeadResidue_intCast
#print axioms covarianceModelPairFactor_abs_le
#print axioms covarianceHeadCompleteMean
#print axioms covarianceHeadCompleteMean_eq
#print axioms covariance_head_completion_error
#print axioms covariance_weighted_head_completion_error

end EllipticFirstMoment
