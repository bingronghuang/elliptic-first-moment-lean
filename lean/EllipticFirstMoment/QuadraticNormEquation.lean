import EllipticFirstMoment.QuadraticUnits

/-!
# Quadratic norm equations for the conductor tail

The norm is the concrete integral quadratic norm.  We first give a uniform
constant for generators in the negative-discriminant case, and identify the
element arising from `4*a^3 + 27*b^2 = ell*q^2`.
-/

namespace EllipticFirstMoment

variable {A B : ℤ}

theorem quadratic_trace_norm_identity (z : QuadraticAlgebra ℤ A B) :
    z.trace ^ 2 - (B ^ 2 + 4 * A) * z.im ^ 2 = 4 * z.norm := by
  simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
  ring

/-- The trace of a norm-one element in a negative-discriminant order has five possibilities. -/
theorem quadratic_norm_one_trace_bounds (hdisc : B ^ 2 + 4 * A < 0)
    (z : QuadraticAlgebra ℤ A B) (hz : z.norm = 1) :
    -2 ≤ z.trace ∧ z.trace ≤ 2 := by
  have h := quadratic_trace_norm_identity z
  rw [hz] at h
  have hm := mul_nonpos_of_nonpos_of_nonneg hdisc.le (sq_nonneg z.im)
  constructor <;> nlinarith [sq_nonneg z.trace]

theorem quadratic_eq_of_norm_trace_sign (hdisc : B ^ 2 + 4 * A ≠ 0)
    {x y : QuadraticAlgebra ℤ A B} (hn : x.norm = y.norm) (ht : x.trace = y.trace)
    (hs : decide (0 ≤ x.im) = decide (0 ≤ y.im)) : x = y := by
  have hx := quadratic_trace_norm_identity x
  have hy := quadratic_trace_norm_identity y
  have hsq : x.im ^ 2 = y.im ^ 2 := by
    have hp : (B ^ 2 + 4 * A) * (x.im ^ 2 - y.im ^ 2) = 0 := by
      rw [hn, ht] at hx
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hdisc)
  have him : x.im = y.im := by
    by_cases hxpos : 0 ≤ x.im <;> by_cases hypos : 0 ≤ y.im <;>
      simp only [hxpos, hypos, decide_true, decide_false] at hs
    · nlinarith
    · contradiction
    · contradiction
    · nlinarith
  have hre : x.re = y.re := by
    simp only [QuadraticAlgebra.trace_def, him] at ht
    omega
  exact QuadraticAlgebra.ext hre him

/-- Ten suffices for the uniform imaginary-quadratic bound; no unit theorem is assumed. -/
theorem card_quadratic_norm_one (hdisc : B ^ 2 + 4 * A < 0)
    (s : Finset (QuadraticAlgebra ℤ A B)) (hn : ∀ z ∈ s, z.norm = 1) : s.card ≤ 10 := by
  classical
  let key (z : QuadraticAlgebra ℤ A B) : ℤ × Bool := (z.trace, decide (0 ≤ z.im))
  let target : Finset (ℤ × Bool) := (Finset.Icc (-2 : ℤ) 2) ×ˢ Finset.univ
  have hmaps : Set.MapsTo key s target := by
    intro z hz
    simp only [target, key, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_univ, and_true]
    exact quadratic_norm_one_trace_bounds hdisc z (hn z hz)
  have hinj : Set.InjOn key s := by
    intro x hx y hy heq
    exact quadratic_eq_of_norm_trace_sign hdisc.ne
      ((hn x hx).trans (hn y hy).symm) (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have h := Finset.card_le_card_of_injOn key hmaps hinj
  norm_num [target, Finset.card_product] at h
  exact h

/-- A fixed imaginary-quadratic association class has a uniform number of generators. -/
theorem card_associated_imaginary (hdisc : B ^ 2 + 4 * A < 0)
    (s : Finset (QuadraticAlgebra ℤ A B)) {n : ℤ} (hn : n ≠ 0)
    (hnorm : ∀ x ∈ s, x.norm = n)
    (hassoc : ∀ x ∈ s, ∀ y ∈ s, Associated x y) : s.card ≤ 10 := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have hx0 : x.norm ≠ 0 := by rw [hnorm x hx]; exact hn
    have hex (y : s) := associated_same_norm_unit
      (hassoc x hx y y.property) ((hnorm x hx).trans (hnorm y y.property).symm) hx0
    let u (y : s) : (QuadraticAlgebra ℤ A B)ˣ := Classical.choose (hex y)
    have hu (y : s) : x * u y = y ∧ (u y : QuadraticAlgebra ℤ A B).norm = 1 :=
      Classical.choose_spec (hex y)
    have hinj : Function.Injective (fun y : s => (u y : QuadraticAlgebra ℤ A B)) := by
      intro y z heq
      apply Subtype.ext
      rw [← (hu y).1, ← (hu z).1]
      exact congrArg (fun v => x * v) heq
    have hbound := card_quadratic_norm_one hdisc
      (Finset.univ.image (fun y : s => (u y : QuadraticAlgebra ℤ A B))) (by
        intro z hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hu y).2)
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_coe] using hbound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    norm_num

theorem card_principal_generators_imaginary [IsDomain (QuadraticAlgebra ℤ A B)]
    (hdisc : B ^ 2 + 4 * A < 0) (s : Finset (QuadraticAlgebra ℤ A B))
    (I : Ideal (QuadraticAlgebra ℤ A B)) {n : ℤ} (hn : n ≠ 0)
    (hnorm : ∀ x ∈ s, x.norm = n) (hideal : ∀ x ∈ s, Ideal.span {x} = I) :
    s.card ≤ 10 := by
  apply card_associated_imaginary hdisc s hn hnorm
  intro x hx y hy
  exact Ideal.span_singleton_eq_span_singleton.mp ((hideal x hx).trans (hideal y hy).symm)

/-- Norm of an integral linear combination, valid also in a maximal quadratic order. -/
theorem quadratic_linearCombination_norm (w : QuadraticAlgebra ℤ A B) (c d : ℤ) :
    ((c : QuadraticAlgebra ℤ A B) + (d : QuadraticAlgebra ℤ A B) * w).norm =
      c ^ 2 + c * d * w.trace + d ^ 2 * w.norm := by
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    Int.cast_id]
  ring

/-- The same element can be formed in any quadratic order containing the square root. -/
def tailElementInOrder (w : QuadraticAlgebra ℤ A B) (b q : ℤ) :
    QuadraticAlgebra ℤ A B := (27 * b : ℤ) + (3 * q : ℤ) * w

theorem tailElementInOrder_norm (w : QuadraticAlgebra ℤ A B) {a b ell q : ℤ}
    (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (hF : 4 * a ^ 3 + 27 * b ^ 2 = ell * q ^ 2) :
    (tailElementInOrder w b q).norm = -108 * a ^ 3 := by
  rw [tailElementInOrder, quadratic_linearCombination_norm, ht, hn]
  nlinarith [hF]

theorem tailElementInOrder_trace (w : QuadraticAlgebra ℤ A B) (b q : ℤ) :
    (tailElementInOrder w b q).trace = 54 * b + 3 * q * w.trace := by
  simp only [tailElementInOrder, QuadraticAlgebra.trace_def, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_id]
  ring

theorem tailElementInOrder_embedding (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (w : QuadraticAlgebra ℤ A B) (b q : ℤ) :
    σ (tailElementInOrder w b q) = 27 * (b : ℝ) + 3 * (q : ℝ) * σ w := by
  simp only [tailElementInOrder, map_add, map_mul, map_intCast, Int.cast_mul, Int.cast_ofNat,
    map_ofNat]

theorem tailElementInOrder_conjugate_embedding (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (w : QuadraticAlgebra ℤ A B) (ht : w.trace = 0) (b q : ℤ) :
    σ (star (tailElementInOrder w b q)) = 27 * (b : ℝ) - 3 * (q : ℝ) * σ w := by
  have h := quadratic_embedding_trace σ (tailElementInOrder w b q)
  rw [tailElementInOrder_trace, ht, mul_zero, add_zero, tailElementInOrder_embedding] at h
  push_cast at h
  linarith

theorem normEquation_real_bound {a b t H : ℝ} (hH : 0 ≤ H)
    (ha : a ^ 3 ≤ H ^ 2) (hb : |b| ≤ H) (ht : t ^ 2 = 108 * a ^ 3 + 729 * b ^ 2) :
    |27 * b + t| ≤ 57 * H := by
  have hb2 : b ^ 2 ≤ H ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg b) hH).mpr hb
  have ht2 : t ^ 2 ≤ (30 * H) ^ 2 := by nlinarith [sq_nonneg H]
  have htbound := abs_le_of_sq_le_sq ht2 (by positivity : 0 ≤ 30 * H)
  calc
    |27 * b + t| ≤ |27 * b| + |t| := abs_add_le _ _
    _ = 27 * |b| + |t| := by rw [abs_mul]; norm_num
    _ ≤ 57 * H := by linarith

/-- Both real embeddings are bounded uniformly in the quadratic order and the square class. -/
theorem tailElementInOrder_embedding_bounds (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (w : QuadraticAlgebra ℤ A B) {a b ell q : ℤ}
    (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (hF : 4 * a ^ 3 + 27 * b ^ 2 = ell * q ^ 2)
    {H : ℝ} (hH : 0 ≤ H) (ha : (a : ℝ) ^ 3 ≤ H ^ 2) (hb : |(b : ℝ)| ≤ H) :
    |σ (tailElementInOrder w b q)| ≤ 57 * H ∧
      |σ (star (tailElementInOrder w b q))| ≤ 57 * H := by
  have htrace := quadratic_embedding_trace σ w
  have hnorm := quadratic_embedding_norm σ w
  rw [ht, Int.cast_zero] at htrace
  rw [hn] at hnorm
  push_cast at hnorm
  have hs : σ (star w) = -σ w := by linarith
  rw [hs] at hnorm
  have hw : (σ w) ^ 2 = 3 * (ell : ℝ) := by nlinarith only [hnorm]
  have hFr : 4 * (a : ℝ) ^ 3 + 27 * (b : ℝ) ^ 2 = (ell : ℝ) * (q : ℝ) ^ 2 := by
    exact_mod_cast hF
  have hterm : (3 * (q : ℝ) * σ w) ^ 2 = 108 * (a : ℝ) ^ 3 + 729 * (b : ℝ) ^ 2 := by
    nlinarith only [hFr, congrArg (fun v : ℝ => 9 * (q : ℝ) ^ 2 * v) hw]
  constructor
  · rw [tailElementInOrder_embedding]
    exact normEquation_real_bound hH ha hb hterm
  · rw [tailElementInOrder_conjugate_embedding σ w ht, sub_eq_add_neg]
    exact normEquation_real_bound hH ha hb (by simpa only [neg_sq] using hterm)

/-- The nonzero integer product supplies the lower embedding bound. -/
theorem quadratic_embedding_lower_bound (σ : QuadraticAlgebra ℤ A B →+* ℝ)
    (z : QuadraticAlgebra ℤ A B) (hn : z.norm ≠ 0)
    {U : ℝ} (hU : 0 < U) (hu : |σ (star z)| ≤ U) : 1 / U ≤ |σ z| := by
  have hn1 : (1 : ℝ) ≤ |(z.norm : ℝ)| := by
    have hpos : (0 : ℤ) < |z.norm| := abs_pos.mpr hn
    exact_mod_cast (show (1 : ℤ) ≤ |z.norm| by omega)
  have heq : |σ z| * |σ (star z)| = |(z.norm : ℝ)| := by
    rw [← abs_mul, quadratic_embedding_norm]
  apply (div_le_iff₀ hU).mpr
  have hmul := mul_le_mul_of_nonneg_left hu (abs_nonneg (σ z))
  nlinarith

theorem tailElementInOrder_injective (w : QuadraticAlgebra ℤ A B) (hw : w.im ≠ 0) :
    Function.Injective (fun bq : ℤ × ℤ => tailElementInOrder w bq.1 bq.2) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [tailElementInOrder, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_add, add_zero,
    zero_mul, mul_zero, Int.cast_id] at hre him
  have hq : x.2 = y.2 := by
    have h' := mul_right_cancel₀ hw him
    omega
  apply Prod.ext
  · rw [hq] at hre
    omega
  · exact hq

/-- The real-quadratic count for the actual `(b,q)` equation in one principal ideal. -/
theorem card_tail_pairs_one_ideal_real [IsDomain (QuadraticAlgebra ℤ A B)]
    (σ : QuadraticAlgebra ℤ A B →+* ℝ) (hσ : Function.Injective σ)
    (w : QuadraticAlgebra ℤ A B) (hw : w.im ≠ 0) {a ell : ℤ} (ha0 : a ≠ 0)
    (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (s : Finset (ℤ × ℤ)) (I : Ideal (QuadraticAlgebra ℤ A B))
    {H : ℝ} (hH : 0 < H) (ha : (a : ℝ) ^ 3 ≤ H ^ 2)
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2)
    (hb : ∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H)
    (hideal : ∀ bq ∈ s, Ideal.span {tailElementInOrder w bq.1 bq.2} = I) :
    s.card ≤ 2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1) := by
  classical
  have hnonzero : -108 * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)
  have hU : 0 < 57 * H := by positivity
  have hcount := card_principal_generators σ hσ
    (s.image (fun bq => tailElementInOrder w bq.1 bq.2)) I hnonzero
    (one_div_pos.mpr hU)
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      exact tailElementInOrder_norm w ht hn (hF bq hbq))
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      exact hideal bq hbq)
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      have hz0 : (tailElementInOrder w bq.1 bq.2).norm ≠ 0 := by
        rw [tailElementInOrder_norm w ht hn (hF bq hbq)]
        exact hnonzero
      exact quadratic_embedding_lower_bound σ _ hz0 hU
        (tailElementInOrder_embedding_bounds σ w ht hn (hF bq hbq)
          hH.le ha (hb bq hbq)).2)
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      exact (tailElementInOrder_embedding_bounds σ w ht hn (hF bq hbq)
        hH.le ha (hb bq hbq)).1)
  rw [Finset.card_image_of_injective _ (tailElementInOrder_injective w hw)] at hcount
  have hlog : Real.log (57 * H) - Real.log (1 / (57 * H)) =
      2 * Real.log (57 * H) := by
    rw [one_div, Real.log_inv]
    ring
  rwa [hlog] at hcount

/-- The imaginary-quadratic count for the actual equation in one principal ideal. -/
theorem card_tail_pairs_one_ideal_imaginary [IsDomain (QuadraticAlgebra ℤ A B)]
    (hdisc : B ^ 2 + 4 * A < 0) (w : QuadraticAlgebra ℤ A B) (hw : w.im ≠ 0)
    {a ell : ℤ} (ha0 : a ≠ 0) (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (s : Finset (ℤ × ℤ)) (I : Ideal (QuadraticAlgebra ℤ A B))
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2)
    (hideal : ∀ bq ∈ s, Ideal.span {tailElementInOrder w bq.1 bq.2} = I) : s.card ≤ 10 := by
  classical
  have hnonzero : -108 * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)
  have hcount := card_principal_generators_imaginary hdisc
    (s.image (fun bq => tailElementInOrder w bq.1 bq.2)) I hnonzero
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      exact tailElementInOrder_norm w ht hn (hF bq hbq))
    (by
      intro z hz
      obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hz
      exact hideal bq hbq)
  simpa only [Finset.card_image_of_injective _ (tailElementInOrder_injective w hw)] using hcount

/-- The real norm-equation count, separated from the remaining ideal-counting input. -/
theorem card_tail_pairs_real_le_ideal_image [IsDomain (QuadraticAlgebra ℤ A B)]
    (σ : QuadraticAlgebra ℤ A B →+* ℝ) (hσ : Function.Injective σ)
    (w : QuadraticAlgebra ℤ A B) (hw : w.im ≠ 0) {a ell : ℤ} (ha0 : a ≠ 0)
    (ht : w.trace = 0) (hn : w.norm = -3 * ell) (s : Finset (ℤ × ℤ))
    {H : ℝ} (hH : 0 < H) (ha : (a : ℝ) ^ 3 ≤ H ^ 2)
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2)
    (hb : ∀ bq ∈ s, |(bq.1 : ℝ)| ≤ H) :
    s.card ≤ (s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2})).card *
      (2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1)) := by
  classical
  rw [Finset.card_eq_sum_card_image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2}) s]
  calc
    _ ≤ ∑ _ ∈ s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2}),
        2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1) := by
      apply Finset.sum_le_sum
      intro I _
      apply card_tail_pairs_one_ideal_real σ hσ w hw ha0 ht hn _ I hH ha
      · intro bq hbq
        exact hF bq (Finset.mem_filter.mp hbq).1
      · intro bq hbq
        exact hb bq (Finset.mem_filter.mp hbq).1
      · intro bq hbq
        exact (Finset.mem_filter.mp hbq).2
    _ = _ := by simp

/-- The imaginary norm-equation count, with only the number of principal ideals left to bound. -/
theorem card_tail_pairs_imaginary_le_ideal_image [IsDomain (QuadraticAlgebra ℤ A B)]
    (hdisc : B ^ 2 + 4 * A < 0) (w : QuadraticAlgebra ℤ A B) (hw : w.im ≠ 0)
    {a ell : ℤ} (ha0 : a ≠ 0) (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (s : Finset (ℤ × ℤ))
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) :
    s.card ≤ (s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2})).card * 10 := by
  classical
  rw [Finset.card_eq_sum_card_image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2}) s]
  calc
    _ ≤ ∑ _ ∈ s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2}), 10 := by
      apply Finset.sum_le_sum
      intro I _
      apply card_tail_pairs_one_ideal_imaginary hdisc w hw ha0 ht hn _ I
      · intro bq hbq
        exact hF bq (Finset.mem_filter.mp hbq).1
      · intro bq hbq
        exact (Finset.mem_filter.mp hbq).2
    _ = _ := by simp

/-- The element used in the conductor-tail norm equation, in the actual quadratic order. -/
def tailQuadraticElement (ell b q : ℤ) : QuadraticAlgebra ℤ (3 * ell) 0 :=
  ⟨27 * b, 3 * q⟩

theorem tailQuadraticElement_norm {a b ell q : ℤ}
    (hF : 4 * a ^ 3 + 27 * b ^ 2 = ell * q ^ 2) :
    (tailQuadraticElement ell b q).norm = -108 * a ^ 3 := by
  simp only [QuadraticAlgebra.norm_def, tailQuadraticElement]
  nlinarith [hF]

theorem tailQuadraticElement_injective (ell : ℤ) :
    Function.Injective (fun bq : ℤ × ℤ => tailQuadraticElement ell bq.1 bq.2) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [tailQuadraticElement] at hre him
  exact Prod.ext (by omega) (by omega)

end EllipticFirstMoment
