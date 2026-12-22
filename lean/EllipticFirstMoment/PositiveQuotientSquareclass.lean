import EllipticFirstMoment.TailRatioArithmetic

/-!
# The squarefree part of a positive integer quotient

This is a general arithmetic component for the eventual conductor connection.
No elliptic-curve conductor is defined here. In particular, the denominator
remains an explicit natural number, and its divisibility into the numerator
is displayed as a hypothesis. This is a development draft; compilation has
not yet succeeded.
-/

namespace EllipticFirstMoment

noncomputable def naturalSquareRootPart (n : ℕ) : ℕ :=
  Classical.choose (exists_sq_mul_squarefree n)

noncomputable def naturalSquarefreePart (n : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree n))

theorem naturalSquarefreePart_squarefree (n : ℕ) : Squarefree (naturalSquarefreePart n) :=
  (Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree n))).2

theorem naturalSquarefreePart_mul_sq (n : ℕ) :
    naturalSquarefreePart n * naturalSquareRootPart n ^ 2 = n := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree n))).1
  dsimp [naturalSquarefreePart, naturalSquareRootPart]
  rw [mul_comm]
  exact h

theorem naturalSquareRootPart_pos {n : ℕ} (hn : 0 < n) : 0 < naturalSquareRootPart n := by
  by_contra h
  have hz : naturalSquareRootPart n = 0 := by omega
  have he := naturalSquarefreePart_mul_sq n
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  omega

/-- Uniqueness includes both the positive squarefree part and the positive square root part. -/
theorem positive_squarefree_square_decomposition_unique {R S s t : ℕ}
    (hR : Squarefree R) (hS : Squarefree S) (hs : 0 < s) (ht : 0 < t)
    (he : R * s ^ 2 = S * t ^ 2) : R = S ∧ s = t := by
  have hRS : R = S := by
    apply Nat.eq_of_factorization_eq hR.ne_zero hS.ne_zero
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_mul hR.ne_zero (pow_ne_zero _ hs.ne'),
      Nat.factorization_mul hS.ne_zero (pow_ne_zero _ ht.ne'),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have hRp := hR.natFactorization_le_one p
    have hSp := hS.natFactorization_le_one p
    omega
  refine ⟨hRS, ?_⟩
  rw [hRS] at he
  have hsq : s ^ 2 = t ^ 2 := mul_left_cancel₀ hS.ne_zero he
  exact (pow_left_inj₀ (Nat.zero_le s) (Nat.zero_le t) (by decide : 2 ≠ 0)).mp hsq

theorem naturalSquarefreePart_eq_of_decomposition {n R s : ℕ}
    (hn : 0 < n) (hR : Squarefree R) (hs : 0 < s) (he : R * s ^ 2 = n) :
    naturalSquarefreePart n = R ∧ naturalSquareRootPart n = s := by
  exact positive_squarefree_square_decomposition_unique
    (naturalSquarefreePart_squarefree n) hR (naturalSquareRootPart_pos hn) hs
    ((naturalSquarefreePart_mul_sq n).trans he.symm)

noncomputable def quotientSquarefreePart (D N : ℕ) : ℕ := naturalSquarefreePart (D / N)

noncomputable def quotientSquareRootPart (D N : ℕ) : ℕ := naturalSquareRootPart (D / N)

theorem positive_quotient_squareclass_spec {D N : ℕ} (hD : 0 < D) (hND : N ∣ D) :
    0 < N ∧ 0 < quotientSquarefreePart D N ∧ 0 < quotientSquareRootPart D N ∧
      Squarefree (quotientSquarefreePart D N) ∧
      D = quotientSquarefreePart D N * quotientSquareRootPart D N ^ 2 * N := by
  have hN : N ≠ 0 := ne_zero_of_dvd_ne_zero hD.ne' hND
  have hQ : 0 < D / N := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hmul : D / N * N = D := Nat.div_mul_cancel hND
    rw [hz, zero_mul] at hmul
    exact hD.ne' hmul.symm
  refine ⟨Nat.pos_of_ne_zero hN,
    Nat.pos_of_ne_zero (naturalSquarefreePart_squarefree (D / N)).ne_zero,
    naturalSquareRootPart_pos hQ, naturalSquarefreePart_squarefree (D / N), ?_⟩
  dsimp [quotientSquarefreePart, quotientSquareRootPart]
  rw [naturalSquarefreePart_mul_sq, Nat.div_mul_cancel hND]

theorem positive_quotient_squareclass_rational {D N : ℕ} (hD : 0 < D) (hND : N ∣ D) :
    (D : ℚ) / N = (quotientSquarefreePart D N : ℚ) * (quotientSquareRootPart D N : ℚ) ^ 2 := by
  have hs := positive_quotient_squareclass_spec hD hND
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hs.1.ne'
  apply (div_eq_iff hN).mpr
  exact_mod_cast hs.2.2.2.2

/-- Any positive squarefree factorization of the same integer quotient agrees
with the two chosen parameters. No arbitrary factorization is an input later. -/
theorem positive_quotient_squareclass_unique {D N R s : ℕ}
    (hD : 0 < D) (hND : N ∣ D) (hR : Squarefree R) (hs : 0 < s)
    (he : D = R * s ^ 2 * N) :
    quotientSquarefreePart D N = R ∧ quotientSquareRootPart D N = s := by
  have hspec := positive_quotient_squareclass_spec hD hND
  have hprod : quotientSquarefreePart D N * quotientSquareRootPart D N ^ 2 = R * s ^ 2 :=
    mul_right_cancel₀ hspec.1.ne' (hspec.2.2.2.2.symm.trans he)
  exact positive_squarefree_square_decomposition_unique
    hspec.2.2.2.1 hR hspec.2.2.1 hs hprod

/-- The large-squarefree-part reduction with the parameters actually defined
from an integer quotient. An actual elliptic conductor still has to be supplied
with its divisibility and local properties. -/
theorem exists_squarefree_divisor_of_large_quotient_squareclass
    {F : ℤ} {N : ℕ} {T : ℝ} (hF : F ≠ 0) (hND : N ∣ 16 * F.natAbs)
    (hT : T < (quotientSquarefreePart (16 * F.natAbs) N : ℝ))
    (hlocal : ∀ p : ℕ, p.Prime → 3 < p → F.natAbs.factorization p = 1 → p ∣ N) :
    ∃ r : ℕ, T / 6 < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧ (r : ℤ) ^ 2 ∣ F := by
  have hD : 0 < 16 * F.natAbs := Nat.mul_pos (by decide)
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hF))
  have hspec := positive_quotient_squareclass_spec hD hND
  exact exists_squarefree_divisor_of_large_ratio hF hspec.1.ne'
    hspec.2.2.2.1 hspec.2.2.2.2 hT hlocal

end EllipticFirstMoment
