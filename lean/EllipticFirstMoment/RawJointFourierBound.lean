import EllipticFirstMoment.RawJointShape
import EllipticFirstMoment.PeriodicFourierLabels

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The actual e, xi and psi sum in the joint central block

The first Fourier modulus remains (c/gcd(c,g0))/e. No character is
lifted to a different modulus. Summing its totient over every actual
divisor e gives exactly the reduced period, so all three finite sums
cost at most c^2. The result is the manuscript's lf:joint-block for
the original contour components at fixed g, including both tails.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

abbrev FixedGFourierDatum (c g : ℕ) :=
  Σ e : (c / c.gcd (cubeDivisorRoot g)).divisors,
    DirichletCharacter ℂ (c / c.gcd (cubeDivisorRoot g) / e.val) × DirichletCharacter ℂ c

/-- The actual Fourier count, including the divisor e, equals
(c/gcd(c,g0))*phi(c), rather than an extra divisor-count multiple. -/
theorem card_fixedGFourierDatum {c : ℕ} [NeZero c] (g : ℕ) :
    Fintype.card (FixedGFourierDatum c g) =
      (c / c.gcd (cubeDivisorRoot g)) * c.totient := by
  let p := c / c.gcd (cubeDivisorRoot g)
  have hp : 0 < p := raw_periodic_reduced_period_pos c (cubeDivisorRoot g)
  have hcard (e : p.divisors) :
      Fintype.card (DirichletCharacter ℂ (p / e.val)) = (p / e.val).totient := by
    letI : NeZero p := ⟨hp.ne'⟩
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    exact card_complexDirichletCharacter _
  change Fintype.card (Σ e : p.divisors,
    DirichletCharacter ℂ (p / e.val) × DirichletCharacter ℂ c) = p * c.totient
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, hcard, card_complexDirichletCharacter c]
  rw [← Finset.sum_mul,
    Finset.sum_coe_sort p.divisors (fun e : ℕ => (p / e).totient),
    Nat.sum_div_divisors, Nat.sum_totient]

theorem card_fixedGFourierDatum_le {c : ℕ} [NeZero c] (g : ℕ) :
    Fintype.card (FixedGFourierDatum c g) ≤ c ^ 2 := by
  rw [card_fixedGFourierDatum, pow_two]
  exact Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.totient_le c)

/-- The literal complete Fourier sum of original central components
at a fixed gcd branch. The k,chi support is still the original one. -/
noncomputable def fixedGCentralBlock {c g : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ)
    (neg : Bool) (ε : ℤ) (b : ℕ → ℂ) (R : Finset ℕ)
    (S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g))) : ℂ :=
  ∑ l : FixedGFourierDatum c g, by
    letI : NeZero (c / c.gcd (cubeDivisorRoot g)) :=
      ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g)).ne'⟩
    letI : NeZero (c / c.gcd (cubeDivisorRoot g) / l.1.val) := ⟨(divisorQuotient_pos l.1).ne'⟩
    exact ∑ x ∈ S, originalCentralComponent G l.2.1 l.2.2 l.1.val w X Y H P K neg ε b R x

/-- All three original Fourier sums have now been included. This is
lf:joint-block at exponent 3*delta, with the true g0 denominator. -/
theorem fixedGCentralBlock_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2) (B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → ∀ w : 𝓢(ℝ × ℝ, ℂ),
      ∀ H P K : ℝ, 1 / 2 ≤ H → 1 ≤ P → 1 / 2 ≤ K →
      ∀ (c c₁ g : ℕ) [NeZero c] [NeZero g],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ → (2 ^ 7 * 3 ^ 7).Coprime c₁ →
        Squarefree c₁ → 8 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (neg : Bool) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ‖fixedGCentralBlock G w X Y H P K neg ε b R S‖ ≤
        (c : ℝ) ^ 2 *
          ((C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
            ((c : ℝ) * (g : ℝ) * P * H * K) ^ (3 * δ) *
            (Real.sqrt (H * K) / (P * Real.sqrt (cubeDivisorRoot g))) *
            Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A) := by
  obtain ⟨U, C, hC, hbound⟩ := original_joint_bound hMS hLS hδ hδmax B
  refine ⟨U, C, hC, ?_⟩
  intro X Y hX hY w H P K hH hP hK c c₁ g _ _ hc hc₁ hcop hsf hc8
    G hG neg ε hε S hpos hdiv R hR b A hA hb
  let M := (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
    ((c : ℝ) * (g : ℝ) * P * H * K) ^ (3 * δ) *
    (Real.sqrt (H * K) / (P * Real.sqrt (cubeDivisorRoot g))) *
    Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let p := c / c.gcd (cubeDivisorRoot g)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g)).ne'⟩
  let F : FixedGFourierDatum c g → ℂ := fun l => by
    letI : NeZero (p / l.1.val) := ⟨(divisorQuotient_pos l.1).ne'⟩
    exact ∑ x ∈ S, originalCentralComponent G l.2.1 l.2.2 l.1.val w X Y H P K neg ε b R x
  have hF (l : FixedGFourierDatum c g) : ‖F l‖ ≤ M := by
    letI : NeZero (p / l.1.val) := ⟨(divisorQuotient_pos l.1).ne'⟩
    exact hbound X Y hX hY w H P K hH hP hK c c₁ g l.1.val (p / l.1.val)
      hc hc₁ hcop hsf hc8 (Nat.dvd_of_mem_divisors l.1.property) rfl
      G hG l.2.1 l.2.2 neg ε hε S hpos hdiv R hR b A hA hb
  have hcard : (Fintype.card (FixedGFourierDatum c g) : ℝ) ≤ (c : ℝ) ^ 2 := by
    exact_mod_cast card_fixedGFourierDatum_le (c := c) g
  calc
    _ ≤ ∑ l : FixedGFourierDatum c g, ‖F l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : FixedGFourierDatum c g, M := Finset.sum_le_sum (fun l _ => hF l)
    _ = (Fintype.card (FixedGFourierDatum c g) : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM

#print axioms card_fixedGFourierDatum
#print axioms card_fixedGFourierDatum_le
#print axioms fixedGCentralBlock
#print axioms fixedGCentralBlock_bound

end EllipticFirstMoment.RawJoint
