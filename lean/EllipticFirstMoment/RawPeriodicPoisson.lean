import EllipticFirstMoment.PeriodicPoissonTwo
import EllipticFirstMoment.PeriodicFourier

/-! The paper's exact raw Poisson normalization for the actual squarefree
cubic trace, relative to the explicitly declared ordinary lattice Poisson input. -/

namespace EllipticFirstMoment

open scoped SchwartzMap BigOperators

variable {c r : ℕ} [NeZero c] [NeZero r]

noncomputable def periodicCubicWeight (G : ZMod c → ZMod c → ℂ)
    (a b : ZMod (c * r)) : ℂ :=
  G (reduceLeft a) (reduceLeft b) * jacobiCubicCoefficient r (reduceRight a) (reduceRight b)

noncomputable def periodicCubicDual (G : ZMod c → ZMod c → ℂ) (h k : ℤ) : ℂ :=
  if IsUnit (k : ZMod r) then
    normalizedPeriodicFourier G ((r : ZMod c)⁻¹ * (h : ZMod c))
      ((r : ZMod c)⁻¹ * (k : ZMod c)) *
        jacobiChar r ((c : ZMod r) * (k : ZMod r)) *
          ZMod.stdAddChar (-(c : ZMod r)⁻¹ * (h : ZMod r) ^ 3 * ((k : ZMod r)⁻¹) ^ 2)
  else 0

theorem normalized_periodic_cubic_transform (hc : c.Coprime r)
    (hr : Squarefree r) (h6 : r.Coprime 6) (G : ZMod c → ZMod c → ℂ) (h k : ℤ) :
    periodicFourier (periodicCubicWeight G) (h : ZMod (c * r)) (k : ZMod (c * r)) /
        ((c * r : ℕ) : ℂ) ^ 2 / (Real.sqrt r : ℂ) =
      ((ArithmeticFunction.moebius r : ℂ) * gaussSum (jacobiChar r) ZMod.stdAddChar /
        (r : ℂ) ^ 2) * periodicCubicDual (r := r) G h k := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hs0 : (Real.sqrt r : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos r))).ne'
  by_cases hk : IsUnit (k : ZMod r)
  · rw [periodicCubicDual, ite_eq_left hk]
    change (∑ a : ZMod (c * r), ∑ b : ZMod (c * r),
      G (reduceLeft a) (reduceLeft b) * jacobiCubicCoefficient r (reduceRight a) (reduceRight b) *
        ZMod.stdAddChar ((h : ZMod (c * r)) * a + (k : ZMod (c * r)) * b)) /
          ((c * r : ℕ) : ℂ) ^ 2 / (Real.sqrt r : ℂ) = _
    rw [periodic_jacobiCubicCoefficient_fourier_unit r hc G h k hk]
    unfold normalizedPeriodicFourier periodicFourier
    simp only [mul_add, Nat.cast_mul]
    field_simp
    ring_nf
  · rw [periodicCubicDual, ite_eq_right hk, mul_zero]
    change (∑ a : ZMod (c * r), ∑ b : ZMod (c * r),
      G (reduceLeft a) (reduceLeft b) * jacobiCubicCoefficient r (reduceRight a) (reduceRight b) *
        ZMod.stdAddChar ((h : ZMod (c * r)) * a + (k : ZMod (c * r)) * b)) /
          ((c * r : ℕ) : ℂ) ^ 2 / (Real.sqrt r : ℂ) = 0
    rw [periodic_jacobiCubicCoefficient_fourier_nonunit r hc hr h6 G h k hk]
    simp

theorem raw_periodic_poisson (poisson : StandardPoissonTwo)
    (hc : c.Coprime r) (hr : Squarefree r) (h6 : r.Coprime 6)
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      jacobiCubicCoefficient r (n.1 : ZMod r) (n.2 : ZMod r) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
          (Real.sqrt r : ℂ) =
      ((ArithmeticFunction.moebius r : ℂ) * gaussSum (jacobiChar r) ZMod.stdAddChar /
        (r : ℂ) ^ 2) * ∑' h : ℤ × ℤ,
          periodicCubicDual (r := r) G h.1 h.2 *
            fourierTwo w (A * h.1 / (c * r)) (B * h.2 / (c * r)) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hp := schwartz_poisson_periodic_two poisson w A B hA hB (c * r) (periodicCubicWeight G)
  simp only [periodicCubicWeight, map_intCast] at hp
  rw [hp]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Nat.cast_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right,
    ← tsum_mul_left]
  apply tsum_congr
  intro h
  have hn := normalized_periodic_cubic_transform hc hr h6 G h.1 h.2
  simp only [Nat.cast_mul] at hn
  calc
    _ = (periodicFourier (periodicCubicWeight G) (h.1 : ZMod (c * r)) (h.2 : ZMod (c * r)) /
        ((c : ℂ) * r) ^ 2 / (Real.sqrt r : ℂ)) *
          fourierTwo w (A * h.1 / (c * r)) (B * h.2 / (c * r)) := by
      field_simp
    _ = _ := by rw [hn]; ring

end EllipticFirstMoment
