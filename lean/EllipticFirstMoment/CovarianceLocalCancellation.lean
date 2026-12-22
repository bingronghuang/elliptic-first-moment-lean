import EllipticFirstMoment.LocalRowMoment
import Mathlib.Data.Nat.Factorization.Basic

/-! Local cancellation in the complete covariance average.
These are identities for the actual cubic character sums, including the
discriminant factor -16 and the good-reduction indicator. They assume no
covariance estimate or Hasse bound. Draft awaiting coordinated build. -/

namespace EllipticFirstMoment

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem shortDiscriminantChar_twist (a b : F) {u : F} (hu : u ≠ 0) :
    quadraticChar F (-16 * (4 * (u ^ 2 * a) ^ 3 + 27 * (u ^ 3 * b) ^ 2)) =
      quadraticChar F (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  have h : -16 * (4 * (u ^ 2 * a) ^ 3 + 27 * (u ^ 3 * b) ^ 2) =
      (u ^ 3) ^ 2 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by ring
  rw [h, map_mul, map_pow, quadraticChar_sq_one (pow_ne_zero 3 hu), one_mul]

theorem cubicLocalCoeff_product_twist (a b : F) {u : F} (hu : u ≠ 0)
    (m n : ℕ) :
    cubicLocalCoeff (u ^ 2 * a) (u ^ 3 * b) m *
      cubicLocalCoeff (u ^ 2 * a) (u ^ 3 * b) n =
    quadraticChar F u ^ (m + n) * (cubicLocalCoeff a b m * cubicLocalCoeff a b n) := by
  rw [cubicLocalCoeff_twist a b hu, cubicLocalCoeff_twist a b hu, pow_add]
  ring

/-- An invariant local weight preserves odd-degree cancellation. The
subsequent results establish invariance for the two actual covariance weights. -/
theorem sum_weighted_cubicLocalCoeff_product_odd (hF : ringChar F ≠ 2)
    (w : F → F → ℤ)
    (hw : ∀ (u : F), u ≠ 0 → ∀ a b,
      w (u ^ 2 * a) (u ^ 3 * b) = w a b)
    {m n : ℕ} (hmn : Odd (m + n)) :
    (∑ a : F, ∑ b : F, w a b *
      (cubicLocalCoeff a b m * cubicLocalCoeff a b n)) = 0 := by
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := F) hF
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hs := sum_twist_reindex
    (fun a b => w a b * (cubicLocalCoeff a b m * cubicLocalCoeff a b n)) hu0
  simp only [hw u hu0, cubicLocalCoeff_product_twist _ _ hu0,
    hu, hmn.neg_one_pow, neg_one_mul, mul_neg, Finset.sum_neg_distrib] at hs
  omega

theorem sum_cubicLocalCoeff_product_odd (hF : ringChar F ≠ 2)
    {m n : ℕ} (hmn : Odd (m + n)) :
    (∑ a : F, ∑ b : F, cubicLocalCoeff a b m * cubicLocalCoeff a b n) = 0 := by
  simpa only [one_mul] using
    sum_weighted_cubicLocalCoeff_product_odd hF (fun _ _ => 1)
      (fun _ _ _ _ => rfl) hmn

theorem sum_good_cubicLocalCoeff_product_odd (hF : ringChar F ≠ 2)
    {m n : ℕ} (hmn : Odd (m + n)) :
    (∑ a : F, ∑ b : F, cubicGood a b *
      (cubicLocalCoeff a b m * cubicLocalCoeff a b n)) = 0 :=
  sum_weighted_cubicLocalCoeff_product_odd hF cubicGood
    (fun _ hu a b => cubicGood_twist a b hu) hmn

theorem sum_discriminant_cubicLocalCoeff_product_odd (hF : ringChar F ≠ 2)
    {m n : ℕ} (hmn : Odd (m + n)) :
    (∑ a : F, ∑ b : F, quadraticChar F (-16 * (4 * a ^ 3 + 27 * b ^ 2)) *
      (cubicLocalCoeff a b m * cubicLocalCoeff a b n)) = 0 :=
  sum_weighted_cubicLocalCoeff_product_odd hF
    (fun a b => quadraticChar F (-16 * (4 * a ^ 3 + 27 * b ^ 2)))
    (fun _ hu a b => shortDiscriminantChar_twist a b hu) hmn

/-- At primes occurring in exactly one twist, a nonzero complete local
average has positive even total degree, hence degree at least two. -/
theorem discriminant_cubicLocalCoeff_product_nonzero_degree
    (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {m n : ℕ}
    (hne : (∑ a : F, ∑ b : F,
      quadraticChar F (-16 * (4 * a ^ 3 + 27 * b ^ 2)) *
        (cubicLocalCoeff a b m * cubicLocalCoeff a b n)) ≠ 0) :
    Even (m + n) ∧ 2 ≤ m + n := by
  have heven : Even (m + n) := Nat.not_odd_iff_even.mp (fun hodd =>
    hne (sum_discriminant_cubicLocalCoeff_product_odd hF hodd))
  have hzero : m + n ≠ 0 := by
    intro hz
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    apply hne
    simpa only [hm, hn, cubicLocalCoeff, localCoeff_zero, mul_one] using
      sum_shortDiscriminantChar hF h2 h3
  refine ⟨heven, ?_⟩
  obtain ⟨k, hk⟩ := heven
  omega

end FiniteField

/-- The degree condition gives the actual square-divisibility obstruction
on the two Dirichlet indices, before the CRT assembly of complete averages. -/
theorem prime_sq_dvd_indices_of_discriminant_local_nonzero {p m n : ℕ}
    [Fact p.Prime] (hp : 3 < p) (hm : m ≠ 0) (hn : n ≠ 0)
    (hne : (∑ a : ZMod p, ∑ b : ZMod p,
      quadraticChar (ZMod p) (-16 * (4 * a ^ 3 + 27 * b ^ 2)) *
        (cubicLocalCoeff a b (m.factorization p) *
          cubicLocalCoeff a b (n.factorization p))) ≠ 0) : p ^ 2 ∣ m * n := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
    omega
  have hdeg := (discriminant_cubicLocalCoeff_product_nonzero_degree hF h2 h3 hne).2
  apply ((Fact.out : p.Prime).pow_dvd_iff_le_factorization (mul_ne_zero hm hn)).mpr
  simpa only [Nat.factorization_mul hm hn, Finsupp.add_apply] using hdeg

#print axioms shortDiscriminantChar_twist
#print axioms cubicLocalCoeff_product_twist
#print axioms sum_weighted_cubicLocalCoeff_product_odd
#print axioms sum_cubicLocalCoeff_product_odd
#print axioms sum_good_cubicLocalCoeff_product_odd
#print axioms sum_discriminant_cubicLocalCoeff_product_odd
#print axioms discriminant_cubicLocalCoeff_product_nonzero_degree
#print axioms prime_sq_dvd_indices_of_discriminant_local_nonzero

end EllipticFirstMoment
