import EllipticFirstMoment.MultiplicativeParseval
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.BigOperators

/-! # One finite Fourier label set for all divisor periods

The `h`-character has modulus `d = (c / gcd c g₀) / e`, which varies with
`g₀,e`. The `r`-character retains modulus `c`. Label the former by its
actual divisor modulus rather than silently changing its zero values.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

abbrev PeriodicFourierLabels (c : ℕ) :=
  (Σ d : c.divisors, DirichletCharacter ℂ d.1) × DirichletCharacter ℂ c

theorem card_periodicFourierLabels {c : ℕ} [NeZero c] :
    Fintype.card (PeriodicFourierLabels c) = c * c.totient := by
  have hd (d : c.divisors) : Fintype.card (DirichletCharacter ℂ d.1) = d.1.totient := by
    haveI : NeZero d.1 := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne c)
      (Nat.mem_divisors.mp d.2).1⟩
    exact card_complexDirichletCharacter d.1
  have hc : Fintype.card (DirichletCharacter ℂ c) = c.totient :=
    card_complexDirichletCharacter c
  change Fintype.card ((Σ d : c.divisors, DirichletCharacter ℂ d.1) ×
    DirichletCharacter ℂ c) = _
  rw [Fintype.card_prod, Fintype.card_sigma, hc]
  simp_rw [hd]
  rw [Finset.sum_coe_sort, Nat.sum_totient]

theorem card_periodicFourierLabels_le {c : ℕ} [NeZero c] :
    Fintype.card (PeriodicFourierLabels c) ≤ c ^ 2 := by
  rw [card_periodicFourierLabels, pow_two]
  exact Nat.mul_le_mul_left c (Nat.totient_le c)

/-- Embed the actual characters without lifting the first one to modulus
`c`, which would introduce extra coprimality zeros. -/
noncomputable def periodicFourierLabel {c : ℕ} [NeZero c] (g₀ e : ℕ)
    (he : e ∣ c / c.gcd g₀)
    (ξ : DirichletCharacter ℂ (c / c.gcd g₀ / e))
    (ψ : DirichletCharacter ℂ c) : PeriodicFourierLabels c :=
  (⟨⟨c / c.gcd g₀ / e, Nat.mem_divisors.mpr
    ⟨(Nat.div_dvd_of_dvd he).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c g₀)), NeZero.ne c⟩⟩, ξ⟩, ψ)

/-- Once `g₀` and the actual first character modulus are fixed, the branch
parameter `e` is unique. Reindexing by divisor moduli creates no extra
branch multiplicity. -/
theorem periodicFourier_branch_unique {c : ℕ} [NeZero c]
    (g₀ e₁ e₂ : ℕ) (h₁ : e₁ ∣ c / c.gcd g₀) (h₂ : e₂ ∣ c / c.gcd g₀)
    (he : c / c.gcd g₀ / e₁ = c / c.gcd g₀ / e₂) : e₁ = e₂ := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hperiod : 0 < c / c.gcd g₀ :=
    Nat.div_pos (Nat.gcd_le_left g₀ hc) (Nat.gcd_pos_of_pos_left g₀ hc)
  have he₁ : 0 < e₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hperiod.ne' h₁)
  have hd : 0 < c / c.gcd g₀ / e₁ :=
    Nat.div_pos (Nat.le_of_dvd hperiod h₁) he₁
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    (c / c.gcd g₀ / e₁) * e₁ = c / c.gcd g₀ := Nat.div_mul_cancel h₁
    _ = (c / c.gcd g₀ / e₂) * e₂ := (Nat.div_mul_cancel h₂).symm
    _ = (c / c.gcd g₀ / e₁) * e₂ := by rw [he]

#print axioms card_periodicFourierLabels
#print axioms periodicFourier_branch_unique

end EllipticFirstMoment
