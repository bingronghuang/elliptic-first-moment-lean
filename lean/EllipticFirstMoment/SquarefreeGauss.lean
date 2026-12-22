import EllipticFirstMoment.PeriodicFourier

/-! # The magnitude of the actual squarefree Jacobi Gauss sum -/

namespace EllipticFirstMoment

open scoped BigOperators

variable (r : ℕ) [NeZero r]

theorem norm_jacobiChar_unit (u : (ZMod r)ˣ) :
    ‖jacobiChar r (u : ZMod r)‖ = 1 := by
  have hn : jacobiChar r (u : ZMod r) ≠ 0 := (u.isUnit.map (jacobiChar r)).ne_zero
  rcases jacobiChar_isQuadratic r (u : ZMod r) with h | h | h
  · exact (hn h).elim
  · rw [h, norm_one]
  · rw [h, norm_neg, norm_one]

theorem norm_jacobi_gaussSum_mulShift (u : (ZMod r)ˣ) :
    ‖gaussSum (jacobiChar r) (ZMod.stdAddChar.mulShift (u : ZMod r))‖ =
      ‖gaussSum (jacobiChar r) ZMod.stdAddChar‖ := by
  rw [gaussSum_mulShift_eq, (jacobiChar_isQuadratic r).inv,
    norm_mul, norm_jacobiChar_unit, one_mul]

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem norm_jacobi_gaussSum_crt (hc : m.Coprime n) :
    ‖gaussSum (jacobiChar (m * n)) ZMod.stdAddChar‖ =
      ‖gaussSum (jacobiChar m) ZMod.stdAddChar‖ *
        ‖gaussSum (jacobiChar n) ZMod.stdAddChar‖ := by
  rw [jacobi_gaussSum_crt hc, norm_mul]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hc.symm
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime m n).mpr hc
  rw [← hu, ← hv, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
    norm_jacobi_gaussSum_mulShift, norm_jacobi_gaussSum_mulShift]

/-- The Gauss sum in `raw:poisson-normalization` has exactly magnitude
`sqrt r`, for every squarefree modulus prime to six. -/
theorem norm_jacobi_gaussSum_squarefree (hr : Squarefree r) (h6 : r.Coprime 6) :
    ‖gaussSum (jacobiChar r) ZMod.stdAddChar‖ = Real.sqrt r := by
  have hall : ∀ (s : ℕ) [NeZero s], Squarefree s → s.Coprime 6 →
      ‖gaussSum (jacobiChar s) ZMod.stdAddChar‖ = Real.sqrt s := by
    intro s
    induction s using induction_on_primes with
    | zero =>
      intro hzero
      exact (NeZero.ne 0 rfl).elim
    | one =>
      intro _ _ _
      simp [gaussSum, jacobiChar_apply, jacobiResidue]
    | prime_mul p a hp ih =>
      intro hpa hs h6
      have ha : a ≠ 0 := by
        intro ha
        apply NeZero.ne (p * a)
        rw [ha, mul_zero]
      haveI : NeZero a := ⟨ha⟩
      haveI : Fact p.Prime := ⟨hp⟩
      have hc : p.Coprime a := Nat.coprime_of_squarefree_mul hs
      have hp3 := prime_gt_three_of_dvd_coprime_six hp (Nat.dvd_mul_right p a) h6
      have hodd : ringChar (ZMod p) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]
        omega
      rw [norm_jacobi_gaussSum_crt hc,
        ih hs.of_mul_right (h6.of_dvd_left (Nat.dvd_mul_left a p)), jacobiChar_prime,
        norm_quadratic_gaussSum hodd ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p),
        ZMod.card, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  exact hall r hr h6

#print axioms norm_jacobi_gaussSum_crt
#print axioms norm_jacobi_gaussSum_squarefree

end EllipticFirstMoment
