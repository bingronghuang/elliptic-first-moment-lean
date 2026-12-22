import EllipticFirstMoment.RawPeriodicPoisson

/-! Exact finite outer-r summation in raw:poisson-normalization. -/

namespace EllipticFirstMoment

open scoped SchwartzMap BigOperators

theorem raw_cubic_weight_summable (poisson : StandardPoissonTwo)
    (c r : ℕ) [NeZero c] [NeZero r] (G : ZMod c → ZMod c → ℂ)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Summable (fun n : ℤ × ℤ => G (n.1 : ZMod c) (n.2 : ZMod c) *
      jacobiCubicCoefficient r (n.1 : ZMod r) (n.2 : ZMod r) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
  have hf : Summable (fun n : ℤ × ℤ => w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
    simpa only [div_eq_inv_mul] using schwartz_two_scaled_summable poisson w
      A⁻¹ B⁻¹ (inv_pos.mpr hA) (inv_pos.mpr hB)
  exact finite_weight_summable
    (fun z : (ZMod c × ZMod c) × (ZMod r × ZMod r) =>
      G z.1.1 z.1.2 * jacobiCubicCoefficient r z.2.1 z.2.2)
    (fun n : ℤ × ℤ => (((n.1 : ZMod c), (n.2 : ZMod c)),
      ((n.1 : ZMod r), (n.2 : ZMod r)))) _ hf

theorem raw_periodic_average_poisson (poisson : StandardPoissonTwo)
    {ι : Type*} [Fintype ι] (c : ℕ) [NeZero c] (rs : ι → ℕ)
    [∀ i, NeZero (rs i)] (hc : ∀ i, c.Coprime (rs i))
    (hr : ∀ i, Squarefree (rs i)) (h6 : ∀ i, (rs i).Coprime 6)
    (G : ZMod c → ZMod c → ℂ) (coeff : ι → ℂ)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ∑ i, coeff i * jacobiCubicCoefficient (rs i)
          (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) / (Real.sqrt (rs i) : ℂ)) /
            ((A * B : ℝ) : ℂ) =
      ∑ i, coeff i * ((ArithmeticFunction.moebius (rs i) : ℂ) *
        gaussSum (jacobiChar (rs i)) ZMod.stdAddChar / (rs i : ℂ) ^ 2) *
          ∑' h : ℤ × ℤ, periodicCubicDual (r := rs i) G h.1 h.2 *
            fourierTwo w (A * h.1 / (c * rs i)) (B * h.2 / (c * rs i)) := by
  have he (n : ℤ × ℤ) :
      G (n.1 : ZMod c) (n.2 : ZMod c) * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        (∑ i, coeff i * jacobiCubicCoefficient (rs i)
          (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) / (Real.sqrt (rs i) : ℂ)) =
      ∑ i, (coeff i / (Real.sqrt (rs i) : ℂ)) *
        (G (n.1 : ZMod c) (n.2 : ZMod c) *
          jacobiCubicCoefficient (rs i) (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) *
            w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (raw_cubic_weight_summable poisson c (rs i) G w A B hA hB).mul_left
      (coeff i / (Real.sqrt (rs i) : ℂ))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [tsum_mul_left]
  have hp := raw_periodic_poisson poisson (hc i) (hr i) (h6 i) G w A B hA hB
  calc
    _ = coeff i * ((∑' n : ℤ × ℤ,
        G (n.1 : ZMod c) (n.2 : ZMod c) *
          jacobiCubicCoefficient (rs i) (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) *
            w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
              (Real.sqrt (rs i) : ℂ)) := by ring
    _ = _ := by rw [hp]; ring

end EllipticFirstMoment
