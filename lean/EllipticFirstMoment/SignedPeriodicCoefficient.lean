import EllipticFirstMoment.PeriodicCoefficientL1
import Mathlib.Data.Int.Basic

/-! The signed second-frequency version of `raw:fourier-l1`. -/

namespace EllipticFirstMoment

open scoped BigOperators

variable {q m : ℕ} [NeZero q] [NeZero m]

theorem gcd_int_residue_val (k : ℤ) : q.gcd (k : ZMod q).val = q.gcd k.natAbs := by
  have h := Int.gcd_emod k (q : ℤ)
  rw [← ZMod.val_intCast k] at h
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using h

noncomputable def signedSampledPeriodicFourier
    (G : ZMod q → ZMod q → ℂ) (L : ℕ) (k : ℤ)
    (x : (ZMod m)ˣ × (ZMod q)ˣ) : ℂ :=
  normalizedPeriodicFourier G
    (((L : ZMod q) * ((x.1 : ZMod m).val : ZMod q)) * (x.2⁻¹ : (ZMod q)ˣ))
    ((k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ))

omit [NeZero m] in
theorem signedSampledPeriodicFourier_eq
    (G : ZMod q → ZMod q → ℂ) (L : ℕ) (k : ℤ) :
    signedSampledPeriodicFourier (m := m) G L k =
      sampledPeriodicFourier G L (k : ZMod q).val := by
  funext x
  simp only [signedSampledPeriodicFourier, sampledPeriodicFourier, periodicSampleMap,
    ZMod.natCast_zmod_val]

/-- Exact L1 estimate for every signed integer frequency k, without
an unproved reduction to its positive dyadic block. -/
theorem signed_periodic_character_coeff_l1_le
    (G : ZMod q → ZMod q → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (d0 e : ℕ) (k : ℤ)
    (he : e ∣ q / q.gcd d0) (hm : m = (q / q.gcd d0) / e) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ q,
      ‖unitFourierCoeff (signedSampledPeriodicFourier G (d0 * e) k) χ‖) ≤
      Real.sqrt (q.gcd k.natAbs) := by
  rw [signedSampledPeriodicFourier_eq]
  simpa only [gcd_int_residue_val] using
    periodic_character_coeff_l1_le G hG d0 e (k : ZMod q).val he hm

end EllipticFirstMoment
