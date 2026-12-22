import EllipticFirstMoment.PoissonTwoInput
import EllipticFirstMoment.ResidueSummationTwo
import EllipticFirstMoment.PeriodicParseval

/-! The periodic two-dimensional normalization, relative ONLY to the ordinary
Schwartz lattice Poisson input explicitly declared in PoissonTwoInput. -/

namespace EllipticFirstMoment

open scoped SchwartzMap FourierTransform BigOperators

theorem schwartz_poisson_periodic_two_fin (poisson : StandardPoissonTwo)
    (f : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (q : ℕ) [NeZero q] (G : ZMod q → ZMod q → ℂ) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod q) (n.2 : ZMod q) *
      f ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) =
      ((A * B / q ^ 2 : ℝ) : ℂ) * ∑' h : ℤ × ℤ,
        fourierTwo f (A * h.1 / q) (B * h.2 / q) *
          ∑ a : Fin q × Fin q, G (a.1.val : ZMod q) (a.2.val : ZMod q) *
            ZMod.stdAddChar ((h.1 * a.1.val + h.2 * a.2.val : ℤ) : ZMod q) := by
  have hf : Summable (fun n : ℤ × ℤ => f ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
    simpa only [div_eq_inv_mul] using schwartz_two_scaled_summable poisson f
      A⁻¹ B⁻¹ (inv_pos.mpr hA) (inv_pos.mpr hB)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hF : Summable (fun h : ℤ × ℤ => fourierTwo f (A * h.1 / q) (B * h.2 / q)) := by
    simpa only [div_mul_eq_mul_div] using schwartz_two_fourier_scaled_summable poisson f
      (A / q) (B / q) (div_pos hA hq) (div_pos hB hq)
  have hs (a : Fin q × Fin q) : Summable (fun h : ℤ × ℤ =>
      G (a.1.val : ZMod q) (a.2.val : ZMod q) *
        (fourierTwo f (A * h.1 / q) (B * h.2 / q) *
          ZMod.stdAddChar ((h.1 * a.1.val + h.2 * a.2.val : ℤ) : ZMod q))) := by
    have hh := finite_weight_summable
      (fun z : ZMod q × ZMod q => ZMod.stdAddChar
        (z.1 * (a.1.val : ZMod q) + z.2 * (a.2.val : ZMod q)))
      (fun n : ℤ × ℤ => ((n.1 : ZMod q), (n.2 : ZMod q))) _ hF
    apply (hh.mul_left (G (a.1.val : ZMod q) (a.2.val : ZMod q))).congr
    intro h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [periodic_weight_pair_sum_residues q G _ hf]
  have hp (a : Fin q × Fin q) :
      (∑' n : ℤ × ℤ, f ((↑(n.1 * q + a.1.val) : ℝ) / A,
        (↑(n.2 * q + a.2.val) : ℝ) / B)) =
        ((A * B / q ^ 2 : ℝ) : ℂ) * ∑' h : ℤ × ℤ,
          fourierTwo f (A * h.1 / q) (B * h.2 / q) *
            ZMod.stdAddChar ((h.1 * a.1.val + h.2 * a.2.val : ℤ) : ZMod q) := by
    refine Eq.trans ?_ (schwartz_poisson_progression_two poisson f A B hA hB q a.1.val a.2.val)
    apply tsum_congr
    intro n
    congr 1
    apply Prod.ext
    · push_cast; congr 1; ring
    · push_cast; congr 1; ring
  simp_rw [hp]
  calc
    _ = ((A * B / q ^ 2 : ℝ) : ℂ) * ∑ a : Fin q × Fin q, ∑' h : ℤ × ℤ,
        G (a.1.val : ZMod q) (a.2.val : ZMod q) *
          (fourierTwo f (A * h.1 / q) (B * h.2 / q) *
            ZMod.stdAddChar ((h.1 * a.1.val + h.2 * a.2.val : ℤ) : ZMod q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [tsum_mul_left]
      ring
    _ = ((A * B / q ^ 2 : ℝ) : ℂ) * ∑' h : ℤ × ℤ, ∑ a : Fin q × Fin q,
        G (a.1.val : ZMod q) (a.2.val : ZMod q) *
          (fourierTwo f (A * h.1 / q) (B * h.2 / q) *
            ZMod.stdAddChar ((h.1 * a.1.val + h.2 * a.2.val : ℤ) : ZMod q)) := by
      rw [Summable.tsum_finsetSum (fun a _ => hs a)]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro h
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem schwartz_poisson_periodic_two (poisson : StandardPoissonTwo)
    (f : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (q : ℕ) [NeZero q] (G : ZMod q → ZMod q → ℂ) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod q) (n.2 : ZMod q) *
      f ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) =
      ((A * B / q ^ 2 : ℝ) : ℂ) * ∑' h : ℤ × ℤ,
        fourierTwo f (A * h.1 / q) (B * h.2 / q) *
          periodicFourier G (h.1 : ZMod q) (h.2 : ZMod q) := by
  rw [schwartz_poisson_periodic_two_fin poisson f A B hA hB q G]
  congr 1
  apply tsum_congr
  intro h
  congr 1
  let e := (ZMod.finEquiv q).toEquiv.prodCongr (ZMod.finEquiv q).toEquiv
  have he := e.sum_comp (fun a : ZMod q × ZMod q =>
    G a.1 a.2 * ZMod.stdAddChar ((h.1 : ZMod q) * a.1 + (h.2 : ZMod q) * a.2))
  have hp : (∑ a : ZMod q × ZMod q,
      G a.1 a.2 * ZMod.stdAddChar ((h.1 : ZMod q) * a.1 + (h.2 : ZMod q) * a.2)) =
      periodicFourier G (h.1 : ZMod q) (h.2 : ZMod q) := by
    rw [Fintype.sum_prod_type]
    rfl
  convert he.trans hp using 1
  apply Finset.sum_congr rfl
  intro a _
  have ha (i : Fin q) : ZMod.finEquiv q i = (i.val : ZMod q) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  simp [e, ha]

end EllipticFirstMoment
