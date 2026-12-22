import EllipticFirstMoment.CovarianceTwistSum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

/-! The actual two-twist character factor and its index zeros.
The quotient is d₁d₂/gcd(d₁,d₂)² from CovarianceTwistSum. Character
identities are consequences of Jacobi multiplicativity, not hypotheses.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem covariance_gcd_square_dvd_product (d₁ d₂ : ℕ) :
    (d₁.gcd d₂) ^ 2 ∣ d₁ * d₂ := by
  simpa only [pow_two] using mul_dvd_mul (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_right d₁ d₂)

theorem covariance_gcd_square_mul_quotient (d₁ d₂ : ℕ) :
    (d₁.gcd d₂) ^ 2 * covarianceTwistQuotient d₁ d₂ = d₁ * d₂ :=
  Nat.mul_div_cancel' (covariance_gcd_square_dvd_product d₁ d₂)

theorem covarianceTwistQuotient_pos {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    0 < covarianceTwistQuotient d₁ d₂ := by
  rw [covarianceTwistQuotient_eq]
  exact mul_pos (Nat.div_gcd_pos_of_pos_left d₂ h₁) (Nat.div_gcd_pos_of_pos_right d₁ h₂)

theorem covarianceTwistQuotient_squarefree {d₁ d₂ : ℕ}
    (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) : Squarefree (covarianceTwistQuotient d₁ d₂) := by
  rw [covarianceTwistQuotient_eq]
  apply (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero h₁.ne_zero)))).mpr
  exact ⟨h₁.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₁ d₂)),
    h₂.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))⟩

theorem covarianceTwistQuotient_coprime_gcd {d₁ d₂ : ℕ}
    (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) :
    (covarianceTwistQuotient d₁ d₂).Coprime (d₁.gcd d₂) := by
  rw [covarianceTwistQuotient_eq]
  apply Nat.Coprime.mul_left
  · exact (Nat.coprime_div_gcd_of_squarefree h₁).of_dvd_right (Nat.gcd_dvd_right d₁ d₂)
  · simpa only [Nat.gcd_comm d₂ d₁] using
      (Nat.coprime_div_gcd_of_squarefree (n := d₁) h₂).of_dvd_right (Nat.gcd_dvd_left d₁ d₂)

theorem covarianceTwistQuotient_coprime_six {d₁ d₂ : ℕ}
    (h₁ : d₁.Coprime 6) (h₂ : d₂.Coprime 6) :
    (covarianceTwistQuotient d₁ d₂).Coprime 6 := by
  exact (h₁.mul_left h₂).of_dvd_left
    (Nat.div_dvd_of_dvd (covariance_gcd_square_dvd_product d₁ d₂))

theorem prime_dvd_div_gcd_iff_of_squarefree {d₁ d₂ p : ℕ}
    (h₁ : Squarefree d₁) (hp : p.Prime) :
    p ∣ d₁ / d₁.gcd d₂ ↔ p ∣ d₁ ∧ ¬ p ∣ d₂ := by
  constructor
  · intro hdiv
    refine ⟨hdiv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₁ d₂)), ?_⟩
    intro h₂
    have hd := Nat.dvd_gcd hdiv h₂
    rw [(Nat.coprime_div_gcd_of_squarefree h₁).gcd_eq_one] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  · rintro ⟨hdiv, hnot⟩
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ d₂)
    rw [← he] at hdiv
    exact (hp.dvd_mul.mp hdiv).resolve_right
      (fun hg => hnot (hg.trans (Nat.gcd_dvd_right d₁ d₂)))

theorem covariance_prime_dvd_quotient_iff {d₁ d₂ p : ℕ}
    (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) (hp : p.Prime) :
    p ∣ covarianceTwistQuotient d₁ d₂ ↔
      (p ∣ d₁ ∧ ¬ p ∣ d₂) ∨ (p ∣ d₂ ∧ ¬ p ∣ d₁) := by
  rw [covarianceTwistQuotient_eq, hp.dvd_mul,
    prime_dvd_div_gcd_iff_of_squarefree h₁ hp]
  have he := prime_dvd_div_gcd_iff_of_squarefree (d₂ := d₁) h₂ hp
  simpa only [Nat.gcd_comm d₂ d₁] using or_congr Iff.rfl he

theorem jacobiSym_square_eq_coprime_indicator (x : ℤ) {g : ℕ} (hg : g ≠ 0) :
    jacobiSym x g ^ 2 = if x.gcd g = 1 then 1 else 0 := by
  letI : NeZero g := ⟨hg⟩
  by_cases hc : x.gcd g = 1
  · rw [if_pos hc, jacobiSym.sq_one hc]
  · rw [if_neg hc, (jacobiSym.eq_zero_iff_not_coprime (a := x) (b := g)).mpr hc]
    norm_num

/-- The exact discriminant-character factor appearing after expansion
of the two-twist square. It also holds for an arbitrary signed integer x. -/
theorem covariance_jacobi_pair (x : ℤ) {d₁ d₂ : ℕ}
    (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    jacobiSym x d₁ * jacobiSym x d₂ =
      jacobiSym x (covarianceTwistQuotient d₁ d₂) *
        (if x.gcd (d₁.gcd d₂) = 1 then 1 else 0) := by
  have hg : 0 < d₁.gcd d₂ := Nat.gcd_pos_of_pos_left d₂ h₁
  have hq := covarianceTwistQuotient_pos h₁ h₂
  calc
    _ = jacobiSym x (d₁ * d₂) := (jacobiSym.mul_right' x h₁.ne' h₂.ne').symm
    _ = jacobiSym x ((d₁.gcd d₂) ^ 2 * covarianceTwistQuotient d₁ d₂) := by
      rw [covariance_gcd_square_mul_quotient]
    _ = jacobiSym x (d₁.gcd d₂) ^ 2 * jacobiSym x (covarianceTwistQuotient d₁ d₂) := by
      rw [jacobiSym.mul_right' x (pow_ne_zero _ hg.ne') hq.ne', jacobiSym.pow_right]
    _ = _ := by rw [jacobiSym_square_eq_coprime_indicator x hg.ne']; ring

theorem jacobiSym_nat_zero_of_prime_dvd {d m p : ℕ} (hd : d ≠ 0)
    (hp : p.Prime) (hpd : p ∣ d) (hpm : p ∣ m) : jacobiSym (m : ℤ) d = 0 := by
  letI : NeZero d := ⟨hd⟩
  apply jacobiSym.eq_zero_iff_not_coprime.mpr
  rw [Int.gcd_natCast_natCast]
  intro he
  have hdiv := Nat.dvd_gcd hpm hpd
  rw [he] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

theorem covariance_twist_index_factorization_zero {d m p : ℕ} (hd : d ≠ 0)
    (hp : p.Prime) (hpd : p ∣ d) (hχ : jacobiSym (m : ℤ) d ≠ 0) :
    m.factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hpm
  exact hχ (jacobiSym_nat_zero_of_prime_dvd hd hp hpd hpm)

#print axioms covariance_gcd_square_dvd_product
#print axioms covariance_gcd_square_mul_quotient
#print axioms covarianceTwistQuotient_pos
#print axioms covarianceTwistQuotient_squarefree
#print axioms covarianceTwistQuotient_coprime_gcd
#print axioms covarianceTwistQuotient_coprime_six
#print axioms prime_dvd_div_gcd_iff_of_squarefree
#print axioms covariance_prime_dvd_quotient_iff
#print axioms jacobiSym_square_eq_coprime_indicator
#print axioms covariance_jacobi_pair
#print axioms jacobiSym_nat_zero_of_prime_dvd
#print axioms covariance_twist_index_factorization_zero

end EllipticFirstMoment
