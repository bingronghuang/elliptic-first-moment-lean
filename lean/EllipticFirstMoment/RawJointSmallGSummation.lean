import EllipticFirstMoment.RawJointSmallG
import EllipticFirstMoment.RawPrincipalFourierReindex
import EllipticFirstMoment.RawOriginalDyadicSummation

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The original small-g central blocks over all H,K scales

The square root in the joint estimate gives three monomials. Each
has nonnegative H,K exponents. The established Schwartz envelope
sum controls their actual dyadic series, including essential lengths
below one. The finite frequency support is the original complete
signed support, with only the already proved zero profiles removed.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

private theorem rpow_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_two, ← Real.sqrt_eq_rpow]

private theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Exactly the three positive H,K powers appearing after lf:joint-block. -/
theorem joint_shape_le_three_monomials {c H P K : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) :
    c ^ 2 * (Real.sqrt (H * K) / P) *
        Real.sqrt (c ^ 2 * K ^ 4 * (1 + H ^ 3 / (c * P * K ^ 2)) + P) ≤
      (c ^ 3 / P) * H ^ (1 / 2 : ℝ) * K ^ (5 / 2 : ℝ) +
        (c ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * H ^ 2 * K ^ (3 / 2 : ℝ) +
        (c ^ 2 / Real.sqrt P) * H ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
  let a := c * K ^ 2
  let b := Real.sqrt c * H * Real.sqrt H * K / Real.sqrt P
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb2 : b ^ 2 = c * H ^ 3 * K ^ 2 / P := by
    dsimp only [b]
    simp only [div_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hH.le, Real.sq_sqrt hP.le]
    ring
  have hinside : c ^ 2 * K ^ 4 * (1 + H ^ 3 / (c * P * K ^ 2)) + P =
      a ^ 2 + b ^ 2 + (Real.sqrt P) ^ 2 := by
    rw [hb2, Real.sq_sqrt hP.le]
    dsimp only [a]
    field_simp [hc.ne', hP.ne', hK.ne']
    <;> ring
  have hroot : Real.sqrt (c ^ 2 * K ^ 4 * (1 + H ^ 3 / (c * P * K ^ 2)) + P) ≤
      a + b + Real.sqrt P := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [hinside]
    nlinarith [mul_nonneg ha hb, mul_nonneg ha (Real.sqrt_nonneg P),
      mul_nonneg hb (Real.sqrt_nonneg P)]
  calc
    _ ≤ c ^ 2 * (Real.sqrt (H * K) / P) * (a + b + Real.sqrt P) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by
      rw [rpow_five_halves hK, rpow_three_halves hK,
        ← Real.sqrt_eq_rpow H, ← Real.sqrt_eq_rpow K, Real.sqrt_mul hH.le]
      dsimp only [a, b]
      field_simp [hP.ne', (Real.sqrt_pos.mpr hP).ne']
      <;> ring_nf
      <;> simp only [Real.sq_sqrt hH.le, Real.sq_sqrt hP.le]
      <;> ring

/-- The original signed small-g central component at its complete support. -/
noncomputable def smallGSignedBlock (w : 𝓢(ℝ × ℝ, ℂ)) (A B P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (ε : ℤ) (neg : Bool) (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let H := RawDyadic.length p.1
  let K := RawDyadic.length p.2
  smallGCentralBlock G w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
    H P K J neg ε b R
    (RawPrincipalFourier.positiveSupport
      (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign neg)) K neg)

/-- The full actual signed small-g series is norm-summable. This keeps
the explicit essential-length expression before its height substitution. -/
theorem smallGSignedBlock_essential_summation
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {t : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P J H₀ K₀ : ℝ,
        1 ≤ P → 1 ≤ J → 0 < H₀ → 0 < K₀ →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ → 8 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ε : ℤ) (neg : Bool), (ε = 1 ∨ ε = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      let F := fun p => smallGSignedBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) P J G ε neg p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ (6 * t) * J ^ (1 / 2 + 20 * t) * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (((c : ℝ) ^ 3 / P) * H₀ ^ (1 / 2 : ℝ) * K₀ ^ (5 / 2 : ℝ) +
          ((c : ℝ) ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * H₀ ^ 2 * K₀ ^ (3 / 2 : ℝ) +
          ((c : ℝ) ^ 2 / Real.sqrt P) * H₀ ^ (1 / 2 : ℝ) * K₀ ^ (1 / 2 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  obtain ⟨U, C₀, hC₀, hblock⟩ := smallGCentralBlock_bound hMS hLS
    (show 0 < 2 * t by positivity) (show 2 * t ≤ 1 / 2 by linarith) 7
  obtain ⟨C₁, hC₁, henv⟩ := raw_five_monomial_envelope_summation ht
  refine ⟨U, C₀ * C₁, by positivity, ?_⟩
  intro w P J H₀ K₀ hP hJ hH₀ hK₀ c c₁ _ hc hc₁ hcop hsf hc8 G hG ε neg hε R hR b C_b hC_b hb
  dsimp only
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let a : Fin 5 → ℝ := ![1 / 2, 2, 1 / 2, 0, 0]
  let d : Fin 5 → ℝ := ![5 / 2, 3 / 2, 1 / 2, 0, 0]
  let v : Fin 5 → ℝ := ![(c : ℝ) ^ 3 / P,
    (c : ℝ) ^ 2 * Real.sqrt c / (P * Real.sqrt P), (c : ℝ) ^ 2 / Real.sqrt P, 0, 0]
  have ha (i : Fin 5) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  have hd (i : Fin 5) : 0 ≤ d i := by fin_cases i <;> norm_num [d]
  have hv (i : Fin 5) : 0 ≤ v i := by fin_cases i <;> dsimp [v] <;> positivity
  have hdegree (i : Fin 5) : a i + d i + 14 * t ≤ 7 := by
    fin_cases i <;> norm_num [a, d] <;> linarith
  obtain ⟨hq, hqtotal⟩ := henv a d v ha hd hv hdegree H₀ K₀ hH₀ hK₀
  let q : ℕ × ℕ → ℝ := fun p => ∑ i : Fin 5,
    v i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (d i + 6 * t) /
      (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)
  let M₀ := C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    ((c : ℝ) * P) ^ (6 * t) * J ^ (1 / 2 + 20 * t)
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hpoly (H K : ℝ) : (∑ i : Fin 5, v i * H ^ (a i) * K ^ (d i)) =
      ((c : ℝ) ^ 3 / P) * H ^ (1 / 2 : ℝ) * K ^ (5 / 2 : ℝ) +
        ((c : ℝ) ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * H ^ 2 * K ^ (3 / 2 : ℝ) +
        ((c : ℝ) ^ 2 / Real.sqrt P) * H ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
    simp [a, d, v, Fin.sum_univ_succ, add_assoc]
  have hweighted {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (D : ℝ) :
      (H ^ (6 * t) * K ^ (6 * t)) * (∑ i : Fin 5, v i * H ^ (a i) * K ^ (d i)) / D ^ 7 =
        ∑ i : Fin 5, v i * (H ^ (a i + 6 * t) * K ^ (d i + 6 * t) / D ^ 7) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_add hH, Real.rpow_add hK]
    ring
  have hden (H K : ℝ) :
      1 + ((c : ℝ) * P / H₀) * H / ((c : ℝ) * P) +
        ((c : ℝ) * P / K₀) * K / ((c : ℝ) * P) = 1 + H / H₀ + K / K₀ := by
    field_simp [hc0.ne', hP0.ne', hH₀.ne', hK₀.ne']
    <;> ring
  have hhalf (n : ℕ) : 1 / 2 ≤ RawDyadic.length n := by
    have hh : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    dsimp only [RawDyadic.length]
    linarith
  let F : ℕ × ℕ → ℂ := fun p =>
    smallGSignedBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) P J G ε neg p R b
  have hpoint (p : ℕ × ℕ) : ‖F p‖ ≤ M₀ * q p := by
    let H := RawDyadic.length p.1
    let K := RawDyadic.length p.2
    have hH : 0 < H := RawDyadic.length_pos p.1
    have hK : 0 < K := RawDyadic.length_pos p.2
    have hh := hblock (((c : ℝ) * P / H₀) * H / ((c : ℝ) * P))
      (((c : ℝ) * P / K₀) * K / ((c : ℝ) * P)) (by positivity) (by positivity)
      w H P K J (hhalf p.1) hP (hhalf p.2) hJ c c₁ hc hc₁ hcop hsf hc8
      G hG neg ε hε
      (RawPrincipalFourier.positiveSupport (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign neg)) K neg)
      R hR b C_b hC_b hb
    rw [hden, show 3 * (2 * t) = 6 * t by ring, show 1 / 2 + 10 * (2 * t) = 1 / 2 + 20 * t by ring] at hh
    have hpowers : ((c : ℝ) * P * H * K) ^ (6 * t) =
        ((c : ℝ) * P) ^ (6 * t) * H ^ (6 * t) * K ^ (6 * t) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (c : ℝ) * P * H) hK.le,
        Real.mul_rpow (by positivity : 0 ≤ (c : ℝ) * P) hH.le]
    rw [hpowers] at hh
    have hshape := joint_shape_le_three_monomials hc0 hH hP0 hK
    rw [← hpoly H K] at hshape
    have hm := mul_le_mul_of_nonneg_left hshape
      (show 0 ≤ (C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
        (1 + H / H₀ + K / K₀) ^ 7) * ((c : ℝ) * P) ^ (6 * t) *
        H ^ (6 * t) * K ^ (6 * t) * J ^ (1 / 2 + 20 * t) * C_b by positivity)
    apply hh.trans
    convert hm using 1 <;> dsimp only [M₀, q, H, K]
    · ring
    · rw [← hweighted (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2)]
      ring
  have hmajor : Summable (fun p : ℕ × ℕ => M₀ * q p) := hq.mul_left M₀
  have hsum : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖F p‖) ≤
      (C₀ * C₁) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ (6 * t) * J ^ (1 / 2 + 20 * t) * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (((c : ℝ) ^ 3 / P) * H₀ ^ (1 / 2 : ℝ) * K₀ ^ (5 / 2 : ℝ) +
          ((c : ℝ) ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * H₀ ^ 2 * K₀ ^ (3 / 2 : ℝ) +
          ((c : ℝ) ^ 2 / Real.sqrt P) * H₀ ^ (1 / 2 : ℝ) * K₀ ^ (1 / 2 : ℝ)) := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, M₀ * q p := hsum.tsum_le_tsum hpoint hmajor
      _ = M₀ * ∑' p : ℕ × ℕ, q p := tsum_mul_left
      _ ≤ M₀ * (C₁ * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
          (∑ i : Fin 5, v i * H₀ ^ (a i) * K₀ ^ (d i))) :=
        mul_le_mul_of_nonneg_left hqtotal hM₀
      _ = _ := by rw [hpoly]; dsimp only [M₀]; ring
  exact ⟨hsum, fun S => (hsum.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal,
    htotal, (norm_tsum_le_tsum_norm hsum).trans htotal⟩

#print axioms joint_shape_le_three_monomials
#print axioms smallGSignedBlock
#print axioms smallGSignedBlock_essential_summation

end EllipticFirstMoment.RawJoint
