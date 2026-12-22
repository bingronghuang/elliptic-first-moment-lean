import EllipticFirstMoment.PeriodicPoisson
import EllipticFirstMoment.ResidueSummation

/-! Poisson summation with an arbitrary finite periodic coefficient.
The periodic weight and all Fourier sums are concrete functions. -/

namespace EllipticFirstMoment

open scoped SchwartzMap FourierTransform BigOperators

theorem schwartz_scaled_summable (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => f (c * n)) :=
  schwartz_summable_int (scaledSchwartz f c hc)

theorem schwartz_poisson_periodic_fin (f : 𝓢(ℝ, ℂ)) (A : ℝ) (hA : 0 < A)
    (q : ℕ) [NeZero q] (G : ZMod q → ℂ) :
    (∑' n : ℤ, G (n : ZMod q) * f ((n : ℝ) / A)) =
      ((A / q : ℝ) : ℂ) * ∑' h : ℤ,
        𝓕 f (A * h / q) * ∑ a : Fin q,
          G (a.val : ZMod q) * ZMod.stdAddChar ((h * a.val : ℤ) : ZMod q) := by
  have hf : Summable (fun n : ℤ => f ((n : ℝ) / A)) := by
    simpa only [div_eq_inv_mul] using schwartz_scaled_summable f A⁻¹ (inv_pos.mpr hA)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hF : Summable (fun h : ℤ => 𝓕 f (A * h / q)) := by
    simpa only [div_mul_eq_mul_div] using
      schwartz_scaled_summable (𝓕 f) (A / q) (div_pos hA hq)
  have hs (a : Fin q) : Summable (fun h : ℤ =>
      G (a.val : ZMod q) * (𝓕 f (A * h / q) *
        ZMod.stdAddChar ((h * a.val : ℤ) : ZMod q))) := by
    have hh := periodic_weight_summable q
      (fun z => ZMod.stdAddChar (z * (a.val : ZMod q))) _ hF
    apply (hh.mul_left (G (a.val : ZMod q))).congr
    intro h
    simp only [Int.cast_mul, Int.cast_natCast]
    ring
  rw [periodic_weight_sum_residues q G _ hf]
  have hp (a : Fin q) : (∑' k : ℤ, f ((↑(k * q + a.val) : ℝ) / A)) =
      ((A / q : ℝ) : ℂ) * ∑' h : ℤ,
        𝓕 f (A * h / q) * ZMod.stdAddChar ((h * a.val : ℤ) : ZMod q) := by
    convert schwartz_poisson_progression f A hA q (a.val : ℤ) using 1
    congr 1
    ext k
    congr 1
    push_cast
    ring
  simp_rw [hp]
  calc
    _ = ((A / q : ℝ) : ℂ) * ∑ a : Fin q, ∑' h : ℤ,
        G (a.val : ZMod q) * (𝓕 f (A * h / q) *
          ZMod.stdAddChar ((h * a.val : ℤ) : ZMod q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [tsum_mul_left]
      ring
    _ = ((A / q : ℝ) : ℂ) * ∑' h : ℤ, ∑ a : Fin q,
        G (a.val : ZMod q) * (𝓕 f (A * h / q) *
          ZMod.stdAddChar ((h * a.val : ℤ) : ZMod q)) := by
      rw [Summable.tsum_finsetSum (fun a _ => hs a)]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro h
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem schwartz_poisson_periodic (f : 𝓢(ℝ, ℂ)) (A : ℝ) (hA : 0 < A)
    (q : ℕ) [NeZero q] (G : ZMod q → ℂ) :
    (∑' n : ℤ, G (n : ZMod q) * f ((n : ℝ) / A)) =
      ((A / q : ℝ) : ℂ) * ∑' h : ℤ,
        𝓕 f (A * h / q) * ∑ a : ZMod q,
          G a * ZMod.stdAddChar ((h : ZMod q) * a) := by
  rw [schwartz_poisson_periodic_fin f A hA q G]
  congr 1
  apply tsum_congr
  intro h
  congr 1
  have he := (ZMod.finEquiv q).toEquiv.sum_comp
    (fun a : ZMod q => G a * ZMod.stdAddChar ((h : ZMod q) * a))
  convert he using 1
  apply Finset.sum_congr rfl
  intro a _
  have ha : ZMod.finEquiv q a = (a.val : ZMod q) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  simp [ha]

end EllipticFirstMoment
