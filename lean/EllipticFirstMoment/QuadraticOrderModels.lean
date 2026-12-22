import EllipticFirstMoment.QuadraticNormEquation
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.Ideal.Operations

/-!
# Maximal quadratic orders for the conductor-tail equation

We construct a maximal integral quadratic order containing a square root of
every nonsquare integer.  This connects the concrete generator bounds to
the integral closure, instead of silently using a nonmaximal square-root order.
-/

namespace EllipticFirstMoment

theorem squarefree_three_mul_isSquare_iff {ell : ℤ} (hs : Squarefree ell) :
    IsSquare (3 * ell) ↔ ell = 3 := by
  constructor
  · intro h
    apply Int.eq_of_squarefree_of_isSquare_mul hs Int.prime_three.squarefree
    simpa only [mul_comm] using h
  · rintro rfl
    exact ⟨3, by norm_num⟩

/-- Explicit even and odd integral bases give a maximal order containing `√D`. -/
theorem exists_maximal_quadratic_root (D : ℤ) (hD : ¬ IsSquare D) :
    ∃ A B : ℤ, ∃ w : QuadraticAlgebra ℤ A B,
      Int.IsFundamentalDiscr (QuadraticAlgebra.discr A B) ∧
      ¬ IsSquare (QuadraticAlgebra.discr A B) ∧ w.trace = 0 ∧ w.norm = -D ∧ w.im ≠ 0 := by
  obtain ⟨e, d, hed, hsf⟩ := exists_sq_mul_squarefree D
  have he : e ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num), zero_mul] at hed
    exact hD (hed ▸ IsSquare.zero)
  have hd : ¬ IsSquare d := by
    intro hs
    exact hD (hed ▸ (IsSquare.sq e).mul hs)
  have hmod0 : d % 4 ≠ 0 := by
    intro h
    have hdiv : (2 : ℤ) * 2 ∣ d := by
      norm_num
      exact Int.dvd_of_emod_eq_zero h
    have hu := hsf 2 hdiv
    have hunit := Int.isUnit_iff_natAbs_eq.mp hu
    norm_num at hunit
  by_cases hmod1 : d % 4 = 1
  · have hdrep : d = 4 * (d / 4) + 1 := by omega
    have hdiscr : QuadraticAlgebra.discr (d / 4) 1 = d := by
      simp only [QuadraticAlgebra.discr_def, one_pow]
      omega
    refine ⟨d / 4, 1, ⟨-e, 2 * e⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdiscr]
      exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hmod1, hsf⟩)
    · rwa [hdiscr]
    · simp only [QuadraticAlgebra.trace_def]
      ring
    · simp only [QuadraticAlgebra.norm_def]
      nlinarith only [hed, congrArg (fun t : ℤ => e ^ 2 * t) hdrep]
    · exact mul_ne_zero (by norm_num) he
  · have hmod23 : d % 4 = 2 ∨ d % 4 = 3 := by omega
    have hdiscr : QuadraticAlgebra.discr d 0 = 4 * d := by
      simp [QuadraticAlgebra.discr_def]
    refine ⟨d, 0, ⟨0, e⟩, ?_, ?_, ?_, ?_, he⟩
    · rw [hdiscr]
      exact Int.isFundamentalDiscr_four_mul.mpr ⟨hsf, hmod23⟩
    · rw [hdiscr]
      intro h
      apply hd
      exact IsSquare.of_mul_right (by norm_num : (4 : ℤ) ≠ 0)
        (by simpa only [mul_comm] using h) ⟨2, by norm_num⟩
    · simp [QuadraticAlgebra.trace_def]
    · simp only [QuadraticAlgebra.norm_def]
      nlinarith only [hed]

/-- The constructed order is the actual integral closure in its quadratic fraction algebra. -/
theorem exists_integralClosure_quadratic_root (D : ℤ) (hD : ¬ IsSquare D) :
    ∃ A B : ℤ, ∃ w : QuadraticAlgebra ℤ A B,
      IsDomain (QuadraticAlgebra ℤ A B) ∧
      IsIntegralClosure (QuadraticAlgebra ℤ A B) ℤ (QuadraticAlgebra ℚ A B) ∧
      w.trace = 0 ∧ w.norm = -D ∧ w.im ≠ 0 := by
  obtain ⟨A, B, w, hfund, hns, ht, hn, hi⟩ := exists_maximal_quadratic_root D hD
  exact ⟨A, B, w, QuadraticAlgebra.Int.isDomain_iff.mpr hns,
    QuadraticAlgebra.Int.isIntegralClosure_iff.mpr hfund, ht, hn, hi⟩

theorem exists_maximal_tail_order {ell : ℤ} (hs : Squarefree ell) (h3 : ell ≠ 3) :
    ∃ A B : ℤ, ∃ w : QuadraticAlgebra ℤ A B,
      IsDomain (QuadraticAlgebra ℤ A B) ∧
      IsIntegralClosure (QuadraticAlgebra ℤ A B) ℤ (QuadraticAlgebra ℚ A B) ∧
      w.trace = 0 ∧ w.norm = -3 * ell ∧ w.im ≠ 0 := by
  have hns : ¬ IsSquare (3 * ell) := fun h => h3 ((squarefree_three_mul_isSquare_iff hs).mp h)
  simpa only [neg_mul] using exists_integralClosure_quadratic_root (3 * ell) hns

/-- The usual positive-discriminant root gives an injective real ring homomorphism. -/
theorem exists_quadratic_real_embedding {A B : ℤ}
    (hp : 0 < QuadraticAlgebra.discr A B) (hn : ¬ IsSquare (QuadraticAlgebra.discr A B)) :
    ∃ σ : QuadraticAlgebra ℤ A B →+* ℝ, Function.Injective σ := by
  let θ : ℝ := ((B : ℝ) + Real.sqrt ((QuadraticAlgebra.discr A B : ℤ) : ℝ)) / 2
  have hirr : Irrational (Real.sqrt ((QuadraticAlgebra.discr A B : ℤ) : ℝ)) :=
    (irrational_sqrt_intCast_iff_of_nonneg hp.le).mpr hn
  have hθirr : Irrational θ := by
    simpa only [Int.cast_ofNat] using (hirr.intCast_add B).div_intCast (by norm_num : (2 : ℤ) ≠ 0)
  have hsqrt : (Real.sqrt ((QuadraticAlgebra.discr A B : ℤ) : ℝ)) ^ 2 =
      (B : ℝ) ^ 2 + 4 * (A : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hp.le)]
    simp [QuadraticAlgebra.discr_def]
  have hθ : θ * θ = (A : ℝ) + (B : ℝ) * θ := by
    dsimp [θ]
    nlinarith only [hsqrt]
  exact ⟨quadraticRealEmbedding θ hθ, quadraticRealEmbedding_injective θ hθ hθirr⟩

theorem quadratic_discriminant_sign_of_trace_zero {A B D : ℤ}
    (w : QuadraticAlgebra ℤ A B) (hi : w.im ≠ 0) (ht : w.trace = 0) (hn : w.norm = -D) :
    (0 < QuadraticAlgebra.discr A B ↔ 0 < D) ∧
      (QuadraticAlgebra.discr A B < 0 ↔ D < 0) := by
  have h := quadratic_trace_norm_identity w
  rw [ht, hn] at h
  have heq : QuadraticAlgebra.discr A B * w.im ^ 2 = 4 * D := by
    simp only [QuadraticAlgebra.discr_def]
    nlinarith only [h]
  have him : 0 < w.im ^ 2 := sq_pos_of_ne_zero hi
  constructor
  · have hiff := mul_pos_iff_of_pos_right him (a := QuadraticAlgebra.discr A B)
    rw [heq] at hiff
    constructor
    · intro hp
      have hx := hiff.mpr hp
      omega
    · intro hp
      exact hiff.mp (by omega)
  · have hiff : QuadraticAlgebra.discr A B * w.im ^ 2 < 0 ↔ QuadraticAlgebra.discr A B < 0 := by
      constructor
      · intro hneg
        rcases mul_neg_iff.mp hneg with h | h
        · exact False.elim ((not_lt_of_ge him.le) h.2)
        · exact h.1
      · intro hneg
        exact mul_neg_of_neg_of_pos hneg him
    rw [heq] at hiff
    constructor
    · intro hp
      have hx := hiff.mpr hp
      omega
    · intro hp
      exact hiff.mp (by omega)

/-- The maximal order and the correct real/imaginary case are available for every nonsplit square class. -/
theorem exists_maximal_tail_order_with_embeddings {ell : ℤ} (hs : Squarefree ell) (h3 : ell ≠ 3) :
    ∃ A B : ℤ, ∃ w : QuadraticAlgebra ℤ A B,
      IsDomain (QuadraticAlgebra ℤ A B) ∧
      IsIntegralClosure (QuadraticAlgebra ℤ A B) ℤ (QuadraticAlgebra ℚ A B) ∧
      w.trace = 0 ∧ w.norm = -3 * ell ∧ w.im ≠ 0 ∧
      (0 < ell → ∃ σ : QuadraticAlgebra ℤ A B →+* ℝ, Function.Injective σ) ∧
      (ell < 0 → QuadraticAlgebra.discr A B < 0) := by
  have hns : ¬ IsSquare (3 * ell) := fun h => h3 ((squarefree_three_mul_isSquare_iff hs).mp h)
  obtain ⟨A, B, w, hfund, hdisc, ht, hn, hi⟩ := exists_maximal_quadratic_root (3 * ell) hns
  have hsign := quadratic_discriminant_sign_of_trace_zero w hi ht hn
  refine ⟨A, B, w, QuadraticAlgebra.Int.isDomain_iff.mpr hdisc,
    QuadraticAlgebra.Int.isIntegralClosure_iff.mpr hfund, ht, ?_, hi, ?_, ?_⟩
  · simpa only [neg_mul] using hn
  · intro hell
    exact exists_quadratic_real_embedding (hsign.1.mpr (by omega)) hdisc
  · intro hell
    exact hsign.2.mpr (by omega)

/-- Each principal ideal arising from the equation divides the principal ideal of its norm. -/
theorem tail_principal_ideal_dvd (w : QuadraticAlgebra ℤ A B) {a b ell q : ℤ}
    (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (hF : 4 * a ^ 3 + 27 * b ^ 2 = ell * q ^ 2) :
    Ideal.span {tailElementInOrder w b q} ∣
      Ideal.span {((-108 * a ^ 3 : ℤ) : QuadraticAlgebra ℤ A B)} := by
  refine ⟨Ideal.span {star (tailElementInOrder w b q)}, ?_⟩
  rw [Ideal.span_singleton_mul_span_singleton]
  have heq := QuadraticAlgebra.algebraMap_norm_eq_mul_star (tailElementInOrder w b q)
  change (((tailElementInOrder w b q).norm : ℤ) : QuadraticAlgebra ℤ A B) =
    tailElementInOrder w b q * star (tailElementInOrder w b q) at heq
  rw [tailElementInOrder_norm w ht hn hF] at heq
  rw [heq]

end EllipticFirstMoment
