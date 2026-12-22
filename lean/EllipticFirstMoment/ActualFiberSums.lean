import EllipticFirstMoment.ActualFiberCount

/-! # Reindexing nonnegative moments by the actual primitive character

This is the finite measure step before using a primitive large sieve. The
weight may be a squared polynomial norm or its integral. No bound on this
weight is assumed except nonnegativity.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

noncomputable def denominatorPrimitiveDataTotal (c g : ℕ)
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (x : Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)) :
    Σ f : ℕ, DirichletCharacter ℂ f :=
  if h : g ∣ c * x.1 ^ 2 then denominatorPrimitiveData c g ψ x.1 h x.2 else ⟨1, 1⟩

theorem denominatorPrimitiveDataTotal_eq (c g : ℕ)
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (x : Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g))
    (hx : g ∣ c * x.1 ^ 2) :
    denominatorPrimitiveDataTotal c g ψ x = denominatorPrimitiveData c g ψ x.1 hx x.2 := by
  simp only [denominatorPrimitiveDataTotal, dif_pos hx]

theorem actual_conductor_fiber_sum_le
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ) (hw : ∀ d, 0 ≤ w d) :
    let δ := denominatorPrimitiveDataTotal c g (denominatorReciprocityTwists c neg v m hm ξ)
    (∑ x ∈ s, w (δ x)) ≤
      ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card : ℝ) ^ 2 *
        ∑ d ∈ s.image δ, w d := by
  dsimp only
  let δ := denominatorPrimitiveDataTotal c g (denominatorReciprocityTwists c neg v m hm ξ)
  let M := 2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p
  have hcard (d : Σ f : ℕ, DirichletCharacter ℂ f) :
      (s.filter (fun x => δ x = d)).card ≤ M.divisors.card ^ 2 := by
    apply actual_conductor_fiber_card hc hs neg v m hm ξ
      (s.filter (fun x => δ x = d))
      (fun x hx => hpos x (Finset.mem_filter.mp hx).1)
      (fun x hx => hdiv x (Finset.mem_filter.mp hx).1)
      (fun x hx => hgauss x (Finset.mem_filter.mp hx).1) d
    intro x hx
    have hd := (Finset.mem_filter.mp hx).2
    simpa only [δ, denominatorPrimitiveDataTotal,
      dif_pos (hdiv x (Finset.mem_filter.mp hx).1)] using hd
  calc
    _ = ∑ d ∈ s.image δ, ((s.filter (fun x => δ x = d)).card : ℝ) * w d := by
      rw [Finset.sum_comp]
      simp only [nsmul_eq_mul, δ]
    _ ≤ ∑ d ∈ s.image δ, (M.divisors.card : ℝ) ^ 2 * w d := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_right _ (hw d)
      exact_mod_cast hcard d
    _ = _ := by rw [← Finset.mul_sum]

/-- Every primitive datum in the actual image has the exact conductor
range required by the primitive large sieve. -/
theorem denominatorPrimitiveDataTotal_image_range
    {c g : ℕ} [NeZero c]
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (K : ℕ) (hK : ∀ x ∈ s, x.1 ≤ 2 * K) :
    ∀ d ∈ s.image (denominatorPrimitiveDataTotal c g ψ),
      0 < d.1 ∧ d.1 ≤ 4 * c * K ^ 2 ∧ d.2.IsPrimitive := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  rw [denominatorPrimitiveDataTotal_eq c g ψ x (hdiv x hx)]
  let χ := changeLevel (Nat.div_dvd_of_dvd (hdiv x hx)) x.2 * ψ x.1
  haveI : NeZero x.1 := ⟨(hpos x hx).ne'⟩
  change 0 < χ.conductor ∧ χ.conductor ≤ 4 * c * K ^ 2 ∧ χ.primitiveCharacter.IsPrimitive
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, ?_, χ.primitiveCharacter_isPrimitive⟩
  calc
    _ ≤ c * x.1 ^ 2 := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (NeZero.ne (c * x.1 ^ 2))) χ.conductor_dvd_level
    _ ≤ c * (2 * K) ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hK x hx) 2)
    _ = _ := by ring

#print axioms actual_conductor_fiber_sum_le
#print axioms denominatorPrimitiveDataTotal_image_range

end EllipticFirstMoment

