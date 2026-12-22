import EllipticFirstMoment.FourierTwoScaling

/-!
# Explicit upstream boundary for ordinary two-dimensional Poisson summation

`StandardPoissonTwo` is a proposition, NOT a new axiom or an instance. It is
the ordinary lattice Poisson theorem for Schwartz functions, with absolute
convergence on both lattices. Results below take it as an explicit argument.
Its multidimensional library proof is still open in this project. The
one-dimensional formula has already been proved without this input.

Reference: Stein--Weiss, Introduction to Fourier Analysis on Euclidean Spaces,
Chapter VII, Corollary 2.6 (the locator is also cited by mathlib's
Analysis.Fourier.PoissonSummation). The primary book text has not yet been
independently checked in this workspace. See UPSTREAM_POISSON_ZH.md.
-/

namespace EllipticFirstMoment

open scoped SchwartzMap FourierTransform BigOperators

def StandardPoissonTwo : Prop :=
  ∀ f : 𝓢(ℝ × ℝ, ℂ),
    Summable (fun n : ℤ × ℤ => f ((n.1 : ℝ), (n.2 : ℝ))) ∧
    Summable (fun n : ℤ × ℤ => fourierTwo f (n.1 : ℝ) (n.2 : ℝ)) ∧
    ∀ x y : ℝ,
      (∑' n : ℤ × ℤ, f (x + n.1, y + n.2)) =
        ∑' h : ℤ × ℤ, fourierTwo f (h.1 : ℝ) (h.2 : ℝ) *
          fourier h.1 (x : UnitAddCircle) * fourier h.2 (y : UnitAddCircle)

theorem schwartz_two_scaled_summable (poisson : StandardPoissonTwo)
    (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Summable (fun n : ℤ × ℤ => f (c * n.1, d * n.2)) :=
  (poisson (scaledSchwartzTwo f c d hc hd)).1

theorem schwartz_two_fourier_scaled_summable (poisson : StandardPoissonTwo)
    (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Summable (fun n : ℤ × ℤ => fourierTwo f (c * n.1) (d * n.2)) := by
  have hs := (poisson (scaledSchwartzTwo f c⁻¹ d⁻¹
    (inv_pos.mpr hc) (inv_pos.mpr hd))).2.1
  simp only [fourierTwo_scaledSchwartz, inv_inv, div_inv_eq_mul] at hs
  have hn : ((c * d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hc.ne' hd.ne'
  apply (hs.mul_left (((c * d : ℝ) : ℂ)⁻¹)).congr
  intro n
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  congr 1 <;> ring

theorem schwartz_poisson_progression_two (poisson : StandardPoissonTwo)
    (f : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (q : ℕ) [NeZero q] (a b : ℤ) :
    (∑' n : ℤ × ℤ, f (((a : ℝ) + q * n.1) / A,
      ((b : ℝ) + q * n.2) / B)) =
      ((A * B / q ^ 2 : ℝ) : ℂ) * ∑' h : ℤ × ℤ,
        fourierTwo f (A * h.1 / q) (B * h.2 / q) *
          ZMod.stdAddChar ((h.1 * a + h.2 * b : ℤ) : ZMod q) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h := (poisson (scaledSchwartzTwo f ((q : ℝ) / A) ((q : ℝ) / B)
    (div_pos hq hA) (div_pos hq hB))).2.2 ((a : ℝ) / q) ((b : ℝ) / q)
  have he (t : ℤ) (x C : ℝ) :
      (q : ℝ) / C * (x / q + t) = (x + q * t) / C := by field_simp
  simp_rw [scaledSchwartzTwo_apply, he] at h
  rw [h]
  simp_rw [fourierTwo_scaledSchwartz, circleFourier_eq_standardAddChar]
  have hfreq (j : ℤ) (C : ℝ) : (j : ℝ) / ((q : ℝ) / C) = C * j / q := by
    rw [div_div_eq_mul_div]; ring
  have hconst : ((q : ℝ) / A)⁻¹ * ((q : ℝ) / B)⁻¹ = A * B / q ^ 2 := by
    field_simp
  simp only [hfreq, hconst, mul_assoc]
  rw [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro h
  simp [Int.cast_add, AddChar.map_add_eq_mul]

end EllipticFirstMoment
