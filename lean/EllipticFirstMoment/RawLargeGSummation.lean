import EllipticFirstMoment.RawLargeGCentralBlock
import EllipticFirstMoment.RawOriginalDyadicSummation
import EllipticFirstMoment.RawPrincipalFourierReindex

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The complete four-sign large-g central series

Every H,K scale and every original signed frequency is included.
The nonnegative dual-length powers allow the same Schwartz envelope
also when either essential length is smaller than one. The cutoff
factor J^(-1/2) is independent of both scale summations.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawLargeGFourSignedBlock (w : 𝓢(ℝ × ℝ, ℂ)) (A B P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let H := RawDyadic.length p.1
  let K := RawDyadic.length p.2
  ∑ σ : Bool × Bool,
    rawLargeGCentralPointwiseBlock w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
      (RawPrincipalFourier.frequencySign σ.2 : ℝ) H P K J G
      (RawPrincipalFourier.frequencySign σ.1)
      (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign σ.2)) R b

theorem rawLargeGFourSignedBlock_essential_summation
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower : ℕ)
    {t : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P J H₀ K₀ : ℝ,
        1 ≤ P → 0 < J → 0 < H₀ → 0 < K₀ →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b →
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      let F := fun p => rawLargeGFourSignedBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) P J G p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
          H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P)) / Real.sqrt J
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  obtain ⟨U, C₀, hC₀, hblock⟩ :=
    rawLargeGCentralPointwiseBlock_monomial_bound hMS c₀ hc₀ divisorPower 7 ht htmax
  obtain ⟨C₁, hC₁, henv⟩ := raw_five_monomial_envelope_summation ht
  refine ⟨U, 4 * C₀ * C₁, by positivity, ?_⟩
  intro w P J H₀ K₀ hP hJ hH₀ hK₀ c c₁ _ hc hc₁ hcop hsf G hG R hR b C_b hC_b hb
  dsimp only
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let a : Fin 5 → ℝ := ![1 / 2, 1 / 2, 2, 2, 0]
  let d : Fin 5 → ℝ := ![2, 1, 1, 0, 0]
  let v : Fin 5 → ℝ := ![Real.sqrt (c : ℝ) / P, 1 / Real.sqrt P,
    1 / P ^ (3 / 2 : ℝ), 1 / (Real.sqrt (c : ℝ) * P), 0]
  have ha (i : Fin 5) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  have hd (i : Fin 5) : 0 ≤ d i := by fin_cases i <;> norm_num [d]
  have hv (i : Fin 5) : 0 ≤ v i := by fin_cases i <;> dsimp [v] <;> positivity
  have hdegree (i : Fin 5) : a i + d i + 14 * t ≤ 7 := by
    fin_cases i <;> norm_num [a, d] <;> linarith
  obtain ⟨hq, hqtotal⟩ := henv a d v ha hd hv hdegree H₀ K₀ hH₀ hK₀
  let q : ℕ × ℕ → ℝ := fun p => ∑ i : Fin 5,
    v i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (d i + 6 * t) /
      (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)
  let M₀ := 4 * C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    (c : ℝ) ^ (5 * t) * P ^ t / Real.sqrt J
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hpoly (H K : ℝ) : (∑ i : Fin 5, v i * H ^ (a i) * K ^ (d i)) =
      Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
        H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt (c : ℝ) * P) := by
    simp [a, d, v, Fin.sum_univ_succ, Real.sqrt_eq_rpow]
    <;> ring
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
    rawLargeGFourSignedBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) P J G p R b
  have hpoint (p : ℕ × ℕ) : ‖F p‖ ≤ M₀ * q p := by
    let H := RawDyadic.length p.1
    let K := RawDyadic.length p.2
    have hH : 0 < H := RawDyadic.length_pos p.1
    have hK : 0 < K := RawDyadic.length_pos p.2
    let N₀ := (C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + H / H₀ + K / K₀) ^ 7) * ((c : ℝ) ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
      (∑ i : Fin 5, v i * H ^ (a i) * K ^ (d i)) / Real.sqrt J
    have hsign (σ : Bool × Bool) :
        ‖rawLargeGCentralPointwiseBlock w (((c : ℝ) * P / H₀) * H / ((c : ℝ) * P))
          (((c : ℝ) * P / K₀) * K / ((c : ℝ) * P))
          (RawPrincipalFourier.frequencySign σ.2 : ℝ) H P K J G
          (RawPrincipalFourier.frequencySign σ.1)
          (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign σ.2)) R b‖ ≤ N₀ := by
      have hεK : (RawPrincipalFourier.frequencySign σ.2 : ℝ) = 1 ∨
          (RawPrincipalFourier.frequencySign σ.2 : ℝ) = -1 := by
        rcases RawPrincipalFourier.frequencySign_spec σ.2 with h | h <;> simp [h]
      have hh := hblock (((c : ℝ) * P / H₀) * H / ((c : ℝ) * P))
        (((c : ℝ) * P / K₀) * K / ((c : ℝ) * P))
        (RawPrincipalFourier.frequencySign σ.2 : ℝ) (by positivity) (by positivity) hεK
        w H P K J (hhalf p.1) hP (hhalf p.2) hJ c c₁ hc hc₁ hcop hsf
        (RawPrincipalFourier.frequencySign σ.1) (RawPrincipalFourier.frequencySign_spec σ.1)
        (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign σ.2)) R hR C_b hC_b b hb G hG
      rw [hden, ← hpoly H K] at hh
      exact hh
    calc
      _ ≤ ∑ _σ : Bool × Bool, N₀ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun σ _ => hsign σ))
      _ = 4 * N₀ := by simp
      _ = M₀ * q p := by
        dsimp only [M₀, q, N₀]
        rw [← hweighted hH hK]
        ring
  have hmajor : Summable (fun p : ℕ × ℕ => M₀ * q p) := hq.mul_left M₀
  have hsum : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖F p‖) ≤
      (4 * C₀ * C₁) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
          H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P)) / Real.sqrt J := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, M₀ * q p := hsum.tsum_le_tsum hpoint hmajor
      _ = M₀ * ∑' p : ℕ × ℕ, q p := tsum_mul_left
      _ ≤ M₀ * (C₁ * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
          (∑ i : Fin 5, v i * H₀ ^ (a i) * K₀ ^ (d i))) :=
        mul_le_mul_of_nonneg_left hqtotal hM₀
      _ = _ := by rw [hpoly]; dsimp only [M₀]; ring
  exact ⟨hsum, fun S => (hsum.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal,
    htotal, (norm_tsum_le_tsum_norm hsum).trans htotal⟩

#print axioms rawLargeGFourSignedBlock
#print axioms rawLargeGFourSignedBlock_essential_summation

end EllipticFirstMoment
