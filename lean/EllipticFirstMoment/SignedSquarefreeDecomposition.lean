import EllipticFirstMoment.QuadraticNormCount
import Mathlib.Data.Nat.Squarefree

/-!
# The signed squarefree decomposition in the conductor tail

The chosen factors below are actual integers.  The positive square root
factor is used to inject a coefficient pair into a norm-equation fiber.
-/

namespace EllipticFirstMoment

noncomputable def integerSquareRootPart (n : ℤ) : ℤ :=
  |Classical.choose (exists_sq_mul_squarefree n)|

noncomputable def integerSquarefreePart (n : ℤ) : ℤ :=
  Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree n))

theorem integerSquarefreePart_squarefree (n : ℤ) : Squarefree (integerSquarefreePart n) :=
  (Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree n))).2

theorem integerSquarefreePart_mul_sq (n : ℤ) :
    integerSquarefreePart n * integerSquareRootPart n ^ 2 = n := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree n))).1
  dsimp [integerSquarefreePart, integerSquareRootPart]
  rw [sq_abs, mul_comm]
  exact h

theorem integerSquareRootPart_pos {n : ℤ} (hn : n ≠ 0) : 0 < integerSquareRootPart n := by
  apply abs_pos.mpr
  intro he
  have h := integerSquarefreePart_mul_sq n
  simp only [integerSquareRootPart, he, abs_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact hn h.symm

theorem squarefree_dvd_integerSquareRootPart {r n : ℤ} (hr : Squarefree r)
    (hdvd : r ^ 2 ∣ n) : r ∣ integerSquareRootPart n := by
  have h : r * r ∣ integerSquarefreePart n * integerSquareRootPart n ^ 2 := by
    rwa [integerSquarefreePart_mul_sq, ← sq]
  exact (hr.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ((integerSquarefreePart_squarefree n).dvd_of_squarefree_of_mul_dvd_mul_right h)

theorem nat_dvd_of_sq_dvd_squarefree_mul_sq {r ell q : ℕ}
    (hell : Squarefree ell) (hq : q ≠ 0) (hdvd : r ^ 2 ∣ ell * q ^ 2) : r ∣ q := by
  have hn : ell * q ^ 2 ≠ 0 := mul_ne_zero hell.ne_zero (pow_ne_zero _ hq)
  have hr2 : r ^ 2 ≠ 0 := ne_zero_of_dvd_ne_zero hn hdvd
  have hr : r ≠ 0 := by intro h; simp [h] at hr2
  apply (Nat.factorization_le_iff_dvd hr hq).mp
  intro p
  have h := (Nat.factorization_le_iff_dvd hr2 hn).mpr hdvd p
  have hs := hell.natFactorization_le_one p
  simp only [Nat.factorization_pow, Nat.factorization_mul hell.ne_zero (pow_ne_zero _ hq),
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  omega

theorem int_dvd_of_sq_dvd_squarefree_mul_sq {r ell q : ℤ}
    (hell : Squarefree ell) (hq : q ≠ 0) (hdvd : r ^ 2 ∣ ell * q ^ 2) : r ∣ q := by
  apply Int.natAbs_dvd_natAbs.mp
  apply nat_dvd_of_sq_dvd_squarefree_mul_sq
    (Int.squarefree_natAbs.mpr hell) (Int.natAbs_ne_zero.mpr hq)
  simpa only [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd

theorem dvd_integerSquareRootPart {r n : ℤ} (hn : n ≠ 0) (hdvd : r ^ 2 ∣ n) :
    r ∣ integerSquareRootPart n := by
  apply int_dvd_of_sq_dvd_squarefree_mul_sq (integerSquarefreePart_squarefree n)
    (integerSquareRootPart_pos hn).ne'
  rwa [integerSquarefreePart_mul_sq]

theorem cubic_discriminant_abs_le {a b : ℤ} {Y : ℝ}
    (ha : |(a : ℝ)| ^ 3 ≤ Y) (hb : |(b : ℝ)| ≤ Real.sqrt Y) (hY : 0 ≤ Y) :
    |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ≤ 31 * Y := by
  have hb2 : (b : ℝ) ^ 2 ≤ Y := by
    have hsq : |(b : ℝ)| ^ 2 ≤ (Real.sqrt Y) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    simpa only [sq_abs, Real.sq_sqrt hY] using hsq
  push_cast
  calc
    |4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2| ≤
        |4 * (a : ℝ) ^ 3| + |27 * (b : ℝ) ^ 2| := abs_add_le _ _
    _ = 4 * |(a : ℝ)| ^ 3 + 27 * (b : ℝ) ^ 2 := by
      simp only [abs_mul, abs_pow, sq_abs]
      norm_num
    _ ≤ 31 * Y := by linarith

theorem integerSquarefreePart_abs_le_of_large_square_divisor
    {n r : ℤ} {M Z : ℝ} (hn : n ≠ 0)
    (hdvd : r ^ 2 ∣ n) (hZ : 0 < Z) (hrZ : Z < (r : ℝ)) (hnM : |(n : ℝ)| ≤ M) :
    |(integerSquarefreePart n : ℝ)| ≤ M / Z ^ 2 := by
  have hq : 0 < integerSquareRootPart n := integerSquareRootPart_pos hn
  have hrq : r ≤ integerSquareRootPart n :=
    Int.le_of_dvd hq (dvd_integerSquareRootPart hn hdvd)
  have hqZ : Z < (integerSquareRootPart n : ℝ) := hrZ.trans_le (by exact_mod_cast hrq)
  have heq : |(integerSquarefreePart n : ℝ)| * (integerSquareRootPart n : ℝ) ^ 2 =
      |(n : ℝ)| := by
    have h := congrArg (fun z : ℤ => |(z : ℝ)|) (integerSquarefreePart_mul_sq n)
    simpa only [Int.cast_mul, Int.cast_pow, abs_mul,
      abs_of_nonneg (sq_nonneg (integerSquareRootPart n : ℝ))] using h
  apply (le_div_iff₀ (sq_pos_of_pos hZ)).mpr
  calc
    |(integerSquarefreePart n : ℝ)| * Z ^ 2 ≤
        |(integerSquarefreePart n : ℝ)| * (integerSquareRootPart n : ℝ) ^ 2 := by
      gcongr
    _ = |(n : ℝ)| := heq
    _ ≤ M := hnM

end EllipticFirstMoment
