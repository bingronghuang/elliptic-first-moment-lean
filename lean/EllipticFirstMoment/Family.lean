import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
The actual integral short models in (eq:family).  No analytic central value
is defined here: a convergent Dirichlet series at the central point cannot
be substituted for analytic continuation.
-/

namespace EllipticFirstMoment

@[ext] structure ShortModel where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace ShortModel

def discriminant (E : ShortModel) : ℤ := -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2)

def height (E : ShortModel) : ℤ := max (4 * |E.a| ^ 3) (27 * E.b ^ 2)

def Primitive (E : ShortModel) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ E.a ∧ (p : ℤ) ^ 6 ∣ E.b)

def InFamily (X : ℝ) (E : ShortModel) : Prop :=
  E.discriminant ≠ 0 ∧ E.Primitive ∧ (E.height : ℝ) ≤ X

def curve (E : ShortModel) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, E.a, E.b⟩

theorem curve_discriminant (E : ShortModel) :
    E.curve.Δ = (E.discriminant : ℚ) := by
  simp only [curve, discriminant, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

theorem curve_isElliptic (E : ShortModel) (h : E.discriminant ≠ 0) :
    E.curve.IsElliptic := by
  constructor
  rw [curve_discriminant, isUnit_iff_ne_zero]
  exact_mod_cast h

def twist (d : ℤ) (E : ShortModel) : ShortModel := ⟨d ^ 2 * E.a, d ^ 3 * E.b⟩

def scale (v : ℤ) (E : ShortModel) : ShortModel := ⟨v ^ 4 * E.a, v ^ 6 * E.b⟩

theorem discriminant_twist (d : ℤ) (E : ShortModel) :
    (E.twist d).discriminant = d ^ 6 * E.discriminant := by
  simp only [twist, discriminant]
  ring

theorem discriminant_scale (v : ℤ) (E : ShortModel) :
    (E.scale v).discriminant = v ^ 12 * E.discriminant := by
  simp only [scale, discriminant]
  ring

theorem height_nonneg (E : ShortModel) : 0 ≤ E.height := by
  exact le_trans (by positivity : 0 ≤ 4 * |E.a| ^ 3) (le_max_left _ _)

theorem height_twist (d : ℤ) (E : ShortModel) :
    (E.twist d).height = d ^ 6 * E.height := by
  have h : 0 ≤ d ^ 6 := by positivity
  simp only [height, twist, abs_mul, abs_pow, sq_abs]
  rw [mul_max_of_nonneg _ _ h]
  congr 1 <;> ring

theorem scale_eq_twist (v : ℤ) (E : ShortModel) :
    E.scale v = E.twist (v ^ 2) := by
  ext <;> simp only [scale, twist] <;> ring

theorem height_scale (v : ℤ) (E : ShortModel) :
    (E.scale v).height = v ^ 12 * E.height := by
  rw [scale_eq_twist, height_twist]
  ring

theorem twist_injective (d : ℤ) (hd : d ≠ 0) :
    Function.Injective (twist d) := by
  intro E F h
  have ha := congrArg ShortModel.a h
  have hb := congrArg ShortModel.b h
  ext
  · exact mul_left_cancel₀ (pow_ne_zero 2 hd) ha
  · exact mul_left_cancel₀ (pow_ne_zero 3 hd) hb

theorem abs_a_le_height (E : ShortModel) : |E.a| ≤ E.height := by
  have h := le_max_left (4 * |E.a| ^ 3) (27 * E.b ^ 2)
  have hsq : |E.a| ≤ |E.a| ^ 2 := by nlinarith [sq_nonneg (|E.a| - 1)]
  have hcu : |E.a| ^ 2 ≤ |E.a| ^ 3 := by
    by_cases hz : E.a = 0
    · simp [hz]
    · have hp : 1 ≤ |E.a| := by
        have hp' : 0 < |E.a| := abs_pos.mpr hz
        omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg |E.a|)]
  unfold height
  nlinarith [abs_nonneg E.a]

theorem abs_b_le_height (E : ShortModel) : |E.b| ≤ E.height := by
  have h := le_max_right (4 * |E.a| ^ 3) (27 * E.b ^ 2)
  have hsq : |E.b| ≤ |E.b| ^ 2 := by nlinarith [sq_nonneg (|E.b| - 1)]
  unfold height
  nlinarith [sq_abs E.b, abs_nonneg E.b]

/-- This proves finiteness of the exact height family, with no L-value input. -/
theorem family_finite (X : ℝ) : {E : ShortModel | E.InFamily X}.Finite := by
  let box := Set.Icc (-⌈X⌉ : ℤ) ⌈X⌉ ×ˢ Set.Icc (-⌈X⌉ : ℤ) ⌈X⌉
  have hbox : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hinj : Function.Injective (fun E : ShortModel => (E.a, E.b)) := by
    intro E F h
    exact ShortModel.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  apply (hbox.preimage hinj.injOn).subset
  intro E hE
  have hh : E.height ≤ ⌈X⌉ := by
    exact_mod_cast (le_trans hE.2.2 (Int.le_ceil X))
  have ha : |E.a| ≤ ⌈X⌉ := le_trans E.abs_a_le_height hh
  have hb : |E.b| ≤ ⌈X⌉ := le_trans E.abs_b_le_height hh
  exact ⟨abs_le.mp ha, abs_le.mp hb⟩

/-- A literal zero-discriminant model, relevant to the omitted qualification
in the displayed formula tail:large-divisor. -/
theorem singular_example : (ShortModel.mk (-3) 2).discriminant = 0 := by
  norm_num [discriminant]

theorem every_square_divides_singular_cubic (r : ℤ) :
    r ^ 2 ∣ (4 * (-3 : ℤ) ^ 3 + 27 * 2 ^ 2) := by
  norm_num

end ShortModel
end EllipticFirstMoment
