import EllipticFirstMoment.CRTDirichlet
import EllipticFirstMoment.PrimePowerGauss

/-!
# Conductor restrictions for arbitrary nonzero Dirichlet Gauss sums

The proof uses actual CRT character factors and the proved prime-power
vanishing lemma. It supplies the conductor restriction in the manuscript's
imprimitive Gauss calculation without assuming that calculation.
-/

namespace EllipticFirstMoment

open DirichletCharacter

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem dirichlet_gaussSum_crt_left_ne_zero (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ (m * n)) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) :
    gaussSum (crtLeftChar hc χ) ZMod.stdAddChar ≠ 0 := by
  rw [dirichlet_gaussSum_crt hc] at hτ
  have he := (mul_ne_zero_iff.mp hτ).1
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hc.symm
  rw [← hu, ZMod.inv_coe_unit, gaussSum_mulShift_eq] at he
  exact (mul_ne_zero_iff.mp he).2

theorem primePower_dvd_conductor_of_gaussSum_ne_zero (p a n : ℕ)
    [Fact p.Prime] [NeZero n] (hc : (p ^ (a + 2)).Coprime n)
    (χ : DirichletCharacter ℂ (p ^ (a + 2) * n))
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) : p ^ (a + 2) ∣ χ.conductor := by
  have hp := primePower_isPrimitive_of_gaussSum_ne_zero p a (crtLeftChar hc χ)
    (dirichlet_gaussSum_crt_left_ne_zero hc χ hτ)
  rw [dirichlet_conductor_crt hc χ, hp]
  exact Nat.dvd_mul_right _ _

theorem gaussSum_changeLevel_eq_of_level_eq {u v : ℕ} [NeZero u] [NeZero v]
    (huv : u = v) (χ : DirichletCharacter ℂ u) :
    gaussSum (changeLevel (dvd_of_eq huv) χ) ZMod.stdAddChar =
      gaussSum χ ZMod.stdAddChar := by
  subst v
  rw [changeLevel_self]

/-- Every prime exponent at least two in the modulus is fully retained in
the actual conductor whenever the standard Gauss sum is nonzero. -/
theorem conductor_factorization_eq_of_gaussSum_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (p : ℕ) (hp : p.Prime) (he : 2 ≤ q.factorization p) :
    χ.conductor.factorization p = q.factorization p := by
  let a := q.factorization p - 2
  let n := q / p ^ q.factorization p
  have ha : a + 2 = q.factorization p := Nat.sub_add_cancel he
  have hn : n ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne q)).ne'
  haveI : NeZero n := ⟨hn⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hq : p ^ (a + 2) * n = q := by
    simpa only [ha, n] using Nat.ordProj_mul_ordCompl_eq_self q p
  have hc : (p ^ (a + 2)).Coprime n :=
    (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left _
  let χ' : DirichletCharacter ℂ (p ^ (a + 2) * n) := changeLevel (dvd_of_eq hq.symm) χ
  have hτ' : gaussSum χ' ZMod.stdAddChar ≠ 0 := by
    simpa only [χ', gaussSum_changeLevel_eq_of_level_eq hq.symm] using hτ
  have hd : p ^ (a + 2) ∣ χ.conductor := by
    simpa only [χ', conductor_changeLevel] using
      primePower_dvd_conductor_of_gaussSum_ne_zero p a n hc χ' hτ'
  have hlo : q.factorization p ≤ χ.conductor.factorization p := by
    rw [← ha]
    exact (hp.pow_dvd_iff_le_factorization χ.conductor_ne_zero).mp hd
  have hhi := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero (NeZero.ne q)).mpr
    χ.conductor_dvd_level
  exact Nat.le_antisymm (hhi p) hlo

/-- Nonvanishing implies the two arithmetic restrictions appearing on the
right of `raw:imprimitive-gauss`: the quotient is squarefree and coprime to
the true primitive conductor. -/
theorem gaussSum_ne_zero_conductor_quotient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) :
    Squarefree (q / χ.conductor) ∧ (q / χ.conductor).Coprime χ.conductor := by
  have hf : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hquot : q / χ.conductor ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level)
      (Nat.pos_of_ne_zero hf)).ne'
  have hdiff (p : ℕ) : (q / χ.conductor).factorization p =
      q.factorization p - χ.conductor.factorization p := by
    rw [Nat.factorization_div χ.conductor_dvd_level, Finsupp.tsub_apply]
  constructor
  · apply Nat.squarefree_of_factorization_le_one hquot
    intro p
    rw [hdiff]
    by_cases hp : p.Prime
    · by_cases he : 2 ≤ q.factorization p
      · rw [conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp he, Nat.sub_self]
        omega
      · omega
    · simp only [Nat.factorization_eq_zero_of_not_prime q hp, zero_tsub]
      omega
  · apply Nat.coprime_of_dvd
    intro p hp hpq hpf
    have h₁ := hp.factorization_pos_of_dvd hquot hpq
    have h₂ := hp.factorization_pos_of_dvd hf hpf
    rw [hdiff] at h₁
    have he : 2 ≤ q.factorization p := by omega
    rw [conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp he] at h₁
    omega

#print axioms conductor_factorization_eq_of_gaussSum_ne_zero
#print axioms gaussSum_ne_zero_conductor_quotient

end EllipticFirstMoment
