import EllipticFirstMoment.FiniteFourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The prime-modulus Fourier formula with the standard exponential

This specializes the finite-field proof to the exact additive-character
convention `exp(2*pi*I*j/p)`. The sign, square-root normalization, cubic phase,
Gauss sum and vanishing `k=0` axis are all explicit.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- The standard additive character has the positive Fourier exponent used
in `raw:finite-transform`. -/
theorem prime_standardAddChar_integer (j : ℤ) :
    ZMod.stdAddChar (j : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * j / p) :=
  ZMod.stdAddChar_coe j

/-- The prime case of `raw:finite-transform`, before adding a coprime
periodic factor. At a prime, the Mobius factor is `-1`. -/
theorem prime_normalizedCubicTrace_fourier (hp : 3 < p) (h k : ZMod p) :
    (∑ a : ZMod p, ∑ b : ZMod p,
      normalizedCubicTrace a b * ZMod.stdAddChar (h * a + k * b)) =
      if k = 0 then 0 else
        -(Real.sqrt p : ℂ) *
          gaussSum (complexQuadraticChar (ZMod p)) ZMod.stdAddChar *
          complexQuadraticChar (ZMod p) k * ZMod.stdAddChar (-(h ^ 3) / k ^ 2) := by
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl]
    apply normalizedCubicTrace_fourier_zero
    rw [ZMod.ringChar_zmod_n]
    omega
  · rw [ite_eq_right hk]
    simpa only [ZMod.card] using
      normalizedCubicTrace_fourier_nonzero ZMod.stdAddChar
        (ZMod.isPrimitive_stdAddChar p) h hk

/-- The same formula for the unnormalized integer cubic trace. -/
theorem prime_cubicTrace_fourier (hp : 3 < p) (h k : ZMod p) :
    (∑ a : ZMod p, ∑ b : ZMod p,
      (cubicTrace a b : ℂ) * ZMod.stdAddChar (h * a + k * b)) =
      if k = 0 then 0 else
        -(p : ℂ) * gaussSum (complexQuadraticChar (ZMod p)) ZMod.stdAddChar *
          complexQuadraticChar (ZMod p) k * ZMod.stdAddChar (-(h ^ 3) / k ^ 2) := by
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl]
    apply cubicTrace_fourier_zero
    rw [ZMod.ringChar_zmod_n]
    omega
  · rw [ite_eq_right hk]
    simpa only [ZMod.card] using
      cubicTrace_fourier_nonzero ZMod.stdAddChar
        (ZMod.isPrimitive_stdAddChar p) h hk

#print axioms prime_standardAddChar_integer
#print axioms prime_normalizedCubicTrace_fourier
#print axioms prime_cubicTrace_fourier

end EllipticFirstMoment
