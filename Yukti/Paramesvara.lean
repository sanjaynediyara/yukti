import Mathlib

/-!
# Parameśvara's rule for the circumradius of a cyclic quadrilateral

Vaṭaśśēri Parameśvaran Nampūtiri (c. 1380–1460 by Wikipedia's *Parameshvara Nambudiri*; other
sources give c. 1360–1455), of Ālattiyūr (ആലത്തിയൂർ) on the northern bank of the Nila
(Bharathappuzha), was a student of Mādhava; his son Dāmodara taught Nīlakaṇṭha. He gave the radius
of the circle through the four corners of a cyclic quadrilateral from its four sides `a, b, c, d`
alone. (Brahmagupta, *Brāhmasphuṭasiddhānta* XII.27, had already given that circle's diameter,
but through a triangle on three of the corners, as the product of two of its sides divided by the
altitude on the third, which needs a diagonal.) Parameśvara's rule is

  `R = ¼ √( (ab + cd)(ac + bd)(ad + bc) / ((s − a)(s − b)(s − c)(s − d)) )`,  `s = (a+b+c+d)/2`.

The rule was later attributed to Simon L'Huilier (1782). See R. C. Gupta, *Parameshvara's rule
for the circumradius of a cyclic quadrilateral*, Historia Mathematica 4 (1977) 67–74.

The rule is classically derived from older facts about the cyclic quadrilateral: Ptolemy's
theorem for the product of the diagonals, the rule for each diagonal (known to Brahmagupta, and
used in later Indian and Kerala texts), and Brahmagupta's formula for the area. These are
classical, and Mathlib already has a geometric Ptolemy; they are proved again here, in the same
setting, alongside the rule. The Lean proof of the rule does not go through Ptolemy or the
diagonal rules: they and the rule are parallel consequences of the same sine identities, and only
Brahmagupta's formula is a step in it.

## The setting

Everything is stated for genuine points on a circle, not for a trigonometric identity with the
geometry left to the reader. A `CyclicQuad` is four points
`Pₖ = R · e^{iθₖ}` in the complex plane, `θ₀ < θ₁ < θ₂ < θ₃ < θ₀ + 2π`, so they lie in order round
the circle of radius `R`. Its sides, diagonals and area are *computed from the points*: the sides
and diagonals are distances, and the area is the shoelace sum `½ ∑ Im(conj Pₖ · Pₖ₊₁)`.

## How the proof goes

1. **Chords.** A chord subtending an arc `2α` has length `2R sin α` (`chord`). So the sides are
   `2R sin α, 2R sin β, 2R sin γ, 2R sin δ`, where the half-arcs `α, β, γ, δ` are positive and add
   up to `π` (`arcs_sum`), and the diagonals are `2R sin(α+β)` and `2R sin(β+γ)`.
2. **Five identities** for four angles adding up to `π` (`sides_ab_cd` … `sines_sq`). Each is
   checked by expanding the sines and cosines of sums and using `sin² + cos² = 1`.
3. **Assembling.** Ptolemy, the diagonals and Brahmagupta's formula each follow from the
   identities by algebra; Parameśvara's rule follows from the identities and Brahmagupta's
   formula.
-/

namespace Yukti.Paramesvara

open Real ComplexConjugate

noncomputable section

/-! ## Five identities for four angles adding up to `π` -/

section Trig

variable {A B C D : ℝ}

lemma sin_cos_of_sum (h : A + B + C + D = π) :
    Real.sin D = Real.sin (A + B + C) ∧ Real.cos D = -Real.cos (A + B + C) := by
  have hD : D = π - (A + B + C) := by linarith
  subst hD
  exact ⟨Real.sin_pi_sub _, Real.cos_pi_sub _⟩

/-- For angles with `A + B + C + D = π`: `sin A sin B + sin C sin D = sin(A+C) sin(B+C)`. -/
theorem sides_ab_cd (h : A + B + C + D = π) :
    Real.sin A * Real.sin B + Real.sin C * Real.sin D =
      Real.sin (A + C) * Real.sin (B + C) := by
  rw [(sin_cos_of_sum h).1]
  simp only [Real.sin_add, Real.cos_add]
  linear_combination (-(Real.sin A * Real.sin B)) * Real.sin_sq_add_cos_sq C

/-- For angles with `A + B + C + D = π`: `sin A sin C + sin B sin D = sin(A+B) sin(B+C)`. -/
theorem sides_ac_bd (h : A + B + C + D = π) :
    Real.sin A * Real.sin C + Real.sin B * Real.sin D =
      Real.sin (A + B) * Real.sin (B + C) := by
  rw [(sin_cos_of_sum h).1]
  simp only [Real.sin_add, Real.cos_add]
  linear_combination (-(Real.sin A * Real.sin C)) * Real.sin_sq_add_cos_sq B

/-- For angles with `A + B + C + D = π`: `sin A sin D + sin B sin C = sin(A+B) sin(A+C)`. -/
theorem sides_ad_bc (h : A + B + C + D = π) :
    Real.sin A * Real.sin D + Real.sin B * Real.sin C =
      Real.sin (A + B) * Real.sin (A + C) := by
  rw [(sin_cos_of_sum h).1]
  simp only [Real.sin_add, Real.cos_add]
  linear_combination (-(Real.sin B * Real.sin C)) * Real.sin_sq_add_cos_sq A

/-- For angles with `A + B + C + D = π`:
`sin 2A + sin 2B + sin 2C + sin 2D = 4 sin(A+B) sin(B+C) sin(A+C)`. -/
theorem sines_double (h : A + B + C + D = π) :
    Real.sin (2 * A) + Real.sin (2 * B) + Real.sin (2 * C) + Real.sin (2 * D) =
      4 * Real.sin (A + B) * Real.sin (B + C) * Real.sin (A + C) := by
  obtain ⟨hs, hc⟩ := sin_cos_of_sum h
  simp only [Real.sin_two_mul]
  rw [hs, hc]
  simp only [Real.sin_add, Real.cos_add]
  set sA := Real.sin A; set cA := Real.cos A; set sB := Real.sin B; set cB := Real.cos B
  set sC := Real.sin C; set cC := Real.cos C
  linear_combination
    (-2 * cB ^ 2 * cC * sC - 2 * cB * cC ^ 2 * sB - 2 * cB * sB * sC ^ 2 - 2 * cC * sB ^ 2 * sC) *
      Real.sin_sq_add_cos_sq A +
    (-2 * cA * cC ^ 2 * sA - 2 * cA * sA * sC ^ 2 - 2 * cC * sC) * Real.sin_sq_add_cos_sq B +
    (-2 * cA * sA - 2 * cB * sB) * Real.sin_sq_add_cos_sq C

/-- For angles with `A + B + C + D = π`:
`sin² A + sin² B − sin² C − sin² D = −2 sin(A+C) sin(B+C) cos(A+B)`. -/
theorem sines_sq (h : A + B + C + D = π) :
    Real.sin A ^ 2 + Real.sin B ^ 2 - Real.sin C ^ 2 - Real.sin D ^ 2 =
      -2 * Real.sin (A + C) * Real.sin (B + C) * Real.cos (A + B) := by
  rw [(sin_cos_of_sum h).1]
  simp only [Real.sin_add, Real.cos_add]
  set sA := Real.sin A; set cA := Real.cos A; set sB := Real.sin B; set cB := Real.cos B
  set sC := Real.sin C; set cC := Real.cos C
  linear_combination
    (-cB ^ 2 * cC ^ 2 - 2 * cC ^ 2 * sB ^ 2 - sB ^ 2 * sC ^ 2 + 1) * Real.sin_sq_add_cos_sq A +
    (cA ^ 2 * cC ^ 2 + cA ^ 2 * sC ^ 2 - 2 * cC ^ 2 - sC ^ 2 + 1) * Real.sin_sq_add_cos_sq B +
    (cA ^ 2 + cB ^ 2 - 2) * Real.sin_sq_add_cos_sq C

/-- A strict "triangle inequality" for sines: for positive `x, y, z` with `x + y + z < π`,
`sin (x + y + z) < sin x + sin y + sin z`. -/
theorem sin_add_three_lt {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + y + z < π) : Real.sin (x + y + z) < Real.sin x + Real.sin y + Real.sin z := by
  -- `sin (u + v) < sin u + sin v` for `u, v ∈ (0, π)`
  have two : ∀ u v : ℝ, 0 < u → u < π → 0 < v → v < π →
      Real.sin (u + v) < Real.sin u + Real.sin v := by
    intro u v hu hu' hv hv'
    have su := Real.sin_pos_of_pos_of_lt_pi hu hu'
    have sv := Real.sin_pos_of_pos_of_lt_pi hv hv'
    have cv : Real.cos v < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hv'.le hv
    have cu : Real.cos u ≤ 1 := Real.cos_le_one u
    rw [Real.sin_add]
    nlinarith
  have h1 := two (x + y) z (by linarith) (by linarith) hz (by linarith)
  have h2 := two x y hx (by linarith) hy (by linarith)
  linarith

end Trig

/-! ## Points on a circle -/

/-- The point at angle `θ` on the circle of radius `R` about the origin: `R · e^{iθ}`. -/
def pt (R θ : ℝ) : ℂ := (R : ℂ) * Complex.exp (θ * Complex.I)

/-- `pt R θ` is at distance `R` from the centre. -/
theorem norm_pt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖pt R θ‖ = R := by
  rw [pt, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR, mul_one]

/-- **Chords.** The distance between the points at angles `θ` and `φ` on a circle of radius `R`
is `2R |sin((θ − φ)/2)|`. -/
theorem chord {R : ℝ} (hR : 0 ≤ R) (θ φ : ℝ) :
    ‖pt R θ - pt R φ‖ = 2 * R * |Real.sin ((θ - φ) / 2)| := by
  have e : Complex.exp (θ * Complex.I) =
      Complex.exp (φ * Complex.I) * Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h : pt R θ - pt R φ = (R : ℂ) * Complex.exp (φ * Complex.I) *
      (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [pt, pt, e]; ring
  rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The shoelace term for two points on the circle:
`Im(conj(R e^{iθ}) · R e^{iφ}) = R² sin(φ − θ)`. -/
theorem shoelace_term (R θ φ : ℝ) :
    (conj (pt R θ) * pt R φ).im = R ^ 2 * Real.sin (φ - θ) := by
  simp only [pt, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Real.sin_sub]
  ring

/-! ## The cyclic quadrilateral -/

/-- Four points in order round a circle of radius `R`: the points `R e^{iθₖ}` with
`θ₀ < θ₁ < θ₂ < θ₃ < θ₀ + 2π`. -/
structure CyclicQuad where
  /-- The radius of the circle. -/
  R : ℝ
  /-- The angles of the four corners. -/
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  θ₃ : ℝ
  hR : 0 < R
  h₀₁ : θ₀ < θ₁
  h₁₂ : θ₁ < θ₂
  h₂₃ : θ₂ < θ₃
  h₃₀ : θ₃ < θ₀ + 2 * π

namespace CyclicQuad

variable (Q : CyclicQuad)

/-- The corners. -/
def P₀ : ℂ := pt Q.R Q.θ₀
def P₁ : ℂ := pt Q.R Q.θ₁
def P₂ : ℂ := pt Q.R Q.θ₂
def P₃ : ℂ := pt Q.R Q.θ₃

/-- The sides, as distances between consecutive corners. -/
def a : ℝ := ‖Q.P₁ - Q.P₀‖
def b : ℝ := ‖Q.P₂ - Q.P₁‖
def c : ℝ := ‖Q.P₃ - Q.P₂‖
def d : ℝ := ‖Q.P₀ - Q.P₃‖

/-- The semiperimeter. -/
def s : ℝ := (Q.a + Q.b + Q.c + Q.d) / 2

/-- The diagonals `P₀P₂` and `P₁P₃`. -/
def p : ℝ := ‖Q.P₂ - Q.P₀‖
def q : ℝ := ‖Q.P₃ - Q.P₁‖

/-- The area, by the shoelace formula `½ ∑ Im(conj Pₖ · Pₖ₊₁)`. -/
def K : ℝ :=
  (1 / 2) * ((conj Q.P₀ * Q.P₁).im + (conj Q.P₁ * Q.P₂).im + (conj Q.P₂ * Q.P₃).im +
    (conj Q.P₃ * Q.P₀).im)

/-- The half-arcs: half the angle each side subtends at the centre. -/
def α : ℝ := (Q.θ₁ - Q.θ₀) / 2
def β : ℝ := (Q.θ₂ - Q.θ₁) / 2
def γ : ℝ := (Q.θ₃ - Q.θ₂) / 2
def δ : ℝ := (Q.θ₀ + 2 * π - Q.θ₃) / 2

/-- The four half-arcs go once round half the circle: `α + β + γ + δ = π`. -/
theorem arcs_sum : Q.α + Q.β + Q.γ + Q.δ = π := by
  simp only [α, β, γ, δ]; ring

theorem α_pos : 0 < Q.α := by have := Q.h₀₁; simp only [α]; linarith
theorem β_pos : 0 < Q.β := by have := Q.h₁₂; simp only [β]; linarith
theorem γ_pos : 0 < Q.γ := by have := Q.h₂₃; simp only [γ]; linarith
theorem δ_pos : 0 < Q.δ := by have := Q.h₃₀; simp only [δ]; linarith

/-- `sin` is positive on any sum of some but not all of the half-arcs. -/
private lemma sin_pos_of {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 h1

private lemma chord_eq {x : ℝ} (h0 : 0 < x) (h1 : x < π) (θ φ : ℝ) (h : (θ - φ) / 2 = x) :
    ‖pt Q.R θ - pt Q.R φ‖ = 2 * Q.R * Real.sin x := by
  rw [chord Q.hR.le, h, abs_of_pos (sin_pos_of h0 h1)]

/-- **Sides as chords.** `a = 2R sin α`. -/
theorem a_eq : Q.a = 2 * Q.R * Real.sin Q.α := by
  have := Q.arcs_sum; have := Q.β_pos; have := Q.γ_pos; have := Q.δ_pos
  exact Q.chord_eq Q.α_pos (by linarith) _ _ rfl

theorem b_eq : Q.b = 2 * Q.R * Real.sin Q.β := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.γ_pos; have := Q.δ_pos
  exact Q.chord_eq Q.β_pos (by linarith) _ _ rfl

theorem c_eq : Q.c = 2 * Q.R * Real.sin Q.γ := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.β_pos; have := Q.δ_pos
  exact Q.chord_eq Q.γ_pos (by linarith) _ _ rfl

theorem d_eq : Q.d = 2 * Q.R * Real.sin Q.δ := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.β_pos; have := Q.γ_pos
  have hd : (Q.θ₀ - Q.θ₃) / 2 = Q.δ - π := by simp only [δ]; ring
  rw [d, P₀, P₃, chord Q.hR.le, hd, Real.sin_sub_pi, abs_neg,
    abs_of_pos (sin_pos_of Q.δ_pos (by linarith))]

/-- **Diagonals as chords.** `p = 2R sin(α + β)`. -/
theorem p_eq : Q.p = 2 * Q.R * Real.sin (Q.α + Q.β) := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.β_pos; have := Q.γ_pos; have := Q.δ_pos
  exact Q.chord_eq (by linarith) (by linarith) _ _ (by simp only [α, β]; ring)

/-- `q = 2R sin(β + γ)`. -/
theorem q_eq : Q.q = 2 * Q.R * Real.sin (Q.β + Q.γ) := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.β_pos; have := Q.γ_pos; have := Q.δ_pos
  exact Q.chord_eq (by linarith) (by linarith) _ _ (by simp only [β, γ]; ring)

/-- **The area.** `K = 2R² sin(α+β) sin(β+γ) sin(α+γ)`. -/
theorem K_eq :
    Q.K = 2 * Q.R ^ 2 * Real.sin (Q.α + Q.β) * Real.sin (Q.β + Q.γ) * Real.sin (Q.α + Q.γ) := by
  have h2 := sines_double Q.arcs_sum
  have e₀ : Q.θ₁ - Q.θ₀ = 2 * Q.α := by simp only [α]; ring
  have e₁ : Q.θ₂ - Q.θ₁ = 2 * Q.β := by simp only [β]; ring
  have e₂ : Q.θ₃ - Q.θ₂ = 2 * Q.γ := by simp only [γ]; ring
  have e₃ : Q.θ₀ - Q.θ₃ = 2 * Q.δ - 2 * π := by simp only [δ]; ring
  simp only [K, P₀, P₁, P₂, P₃, shoelace_term]
  rw [e₀, e₁, e₂, e₃, Real.sin_sub_two_pi]
  linear_combination (Q.R ^ 2 / 2) * h2

/-- The area is positive. -/
theorem K_pos : 0 < Q.K := by
  have := Q.arcs_sum; have := Q.α_pos; have := Q.β_pos; have := Q.γ_pos; have := Q.δ_pos
  rw [K_eq]
  have := sin_pos_of (x := Q.α + Q.β) (by linarith) (by linarith)
  have := sin_pos_of (x := Q.β + Q.γ) (by linarith) (by linarith)
  have := sin_pos_of (x := Q.α + Q.γ) (by linarith) (by linarith)
  have := Q.hR
  positivity

/-! ## Ptolemy, the diagonals, Brahmagupta, Parameśvara -/

/-- **Ptolemy's theorem.** The product of the diagonals is the sum of the products of opposite
sides: `p q = a c + b d`. -/
theorem ptolemy : Q.p * Q.q = Q.a * Q.c + Q.b * Q.d := by
  rw [p_eq, q_eq, a_eq, b_eq, c_eq, d_eq]
  linear_combination (-4 * Q.R ^ 2) * sides_ac_bd Q.arcs_sum

/-- **The diagonals.** `p² (ab + cd) = (ac + bd)(ad + bc)`: the rule
`p = √((ac+bd)(ad+bc)/(ab+cd))` for the diagonal `P₀P₂`. -/
theorem diagonal_p :
    Q.p ^ 2 * (Q.a * Q.b + Q.c * Q.d) =
      (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) := by
  have h1 := sides_ab_cd Q.arcs_sum
  have h2 := sides_ac_bd Q.arcs_sum
  have h3 := sides_ad_bc Q.arcs_sum
  rw [p_eq, a_eq, b_eq, c_eq, d_eq]
  set sA := Real.sin Q.α; set sB := Real.sin Q.β; set sC := Real.sin Q.γ
  set sD := Real.sin Q.δ
  have X1 : (2 * Q.R * sA) * (2 * Q.R * sB) + (2 * Q.R * sC) * (2 * Q.R * sD) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.γ) * Real.sin (Q.β + Q.γ)) := by
    rw [← h1]; ring
  have X2 : (2 * Q.R * sA) * (2 * Q.R * sC) + (2 * Q.R * sB) * (2 * Q.R * sD) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.β + Q.γ)) := by
    rw [← h2]; ring
  have X3 : (2 * Q.R * sA) * (2 * Q.R * sD) + (2 * Q.R * sB) * (2 * Q.R * sC) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.α + Q.γ)) := by
    rw [← h3]; ring
  rw [X1, X2, X3]; ring

/-- `q² (ad + bc) = (ac + bd)(ab + cd)`: the rule `q = √((ac+bd)(ab+cd)/(ad+bc))` for the diagonal
`P₁P₃`. -/
theorem diagonal_q :
    Q.q ^ 2 * (Q.a * Q.d + Q.b * Q.c) =
      (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.b + Q.c * Q.d) := by
  have h1 := sides_ab_cd Q.arcs_sum
  have h2 := sides_ac_bd Q.arcs_sum
  have h3 := sides_ad_bc Q.arcs_sum
  rw [q_eq, a_eq, b_eq, c_eq, d_eq]
  set sA := Real.sin Q.α; set sB := Real.sin Q.β; set sC := Real.sin Q.γ
  set sD := Real.sin Q.δ
  have X1 : (2 * Q.R * sA) * (2 * Q.R * sB) + (2 * Q.R * sC) * (2 * Q.R * sD) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.γ) * Real.sin (Q.β + Q.γ)) := by
    rw [← h1]; ring
  have X2 : (2 * Q.R * sA) * (2 * Q.R * sC) + (2 * Q.R * sB) * (2 * Q.R * sD) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.β + Q.γ)) := by
    rw [← h2]; ring
  have X3 : (2 * Q.R * sA) * (2 * Q.R * sD) + (2 * Q.R * sB) * (2 * Q.R * sC) =
      4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.α + Q.γ)) := by
    rw [← h3]; ring
  rw [X1, X2, X3]; ring

/-- The three "sums of products of sides" in terms of the half-arcs. -/
private lemma three_sums :
    Q.a * Q.b + Q.c * Q.d = 4 * Q.R ^ 2 * (Real.sin (Q.α + Q.γ) * Real.sin (Q.β + Q.γ)) ∧
    Q.a * Q.c + Q.b * Q.d = 4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.β + Q.γ)) ∧
    Q.a * Q.d + Q.b * Q.c = 4 * Q.R ^ 2 * (Real.sin (Q.α + Q.β) * Real.sin (Q.α + Q.γ)) := by
  have h1 := sides_ab_cd Q.arcs_sum
  have h2 := sides_ac_bd Q.arcs_sum
  have h3 := sides_ad_bc Q.arcs_sum
  rw [a_eq, b_eq, c_eq, d_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]; ring
  · rw [← h2]; ring
  · rw [← h3]; ring

/-- **Brahmagupta's formula.** The square of the area is `(s − a)(s − b)(s − c)(s − d)`. -/
theorem brahmagupta : Q.K ^ 2 = (Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d) := by
  -- 16 (s−a)(s−b)(s−c)(s−d) = 4(ab+cd)² − (a²+b²−c²−d²)² holds for any four numbers
  have poly : 16 * ((Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d)) =
      4 * (Q.a * Q.b + Q.c * Q.d) ^ 2 - (Q.a ^ 2 + Q.b ^ 2 - Q.c ^ 2 - Q.d ^ 2) ^ 2 := by
    simp only [s]; ring
  have hX := (Q.three_sums).1
  have hY : Q.a ^ 2 + Q.b ^ 2 - Q.c ^ 2 - Q.d ^ 2 =
      4 * Q.R ^ 2 * (-2 * Real.sin (Q.α + Q.γ) * Real.sin (Q.β + Q.γ) * Real.cos (Q.α + Q.β)) := by
    rw [← sines_sq Q.arcs_sum, a_eq, b_eq, c_eq, d_eq]; ring
  have pyth := Real.sin_sq_add_cos_sq (Q.α + Q.β)
  have key : 16 * Q.K ^ 2 =
      4 * (Q.a * Q.b + Q.c * Q.d) ^ 2 - (Q.a ^ 2 + Q.b ^ 2 - Q.c ^ 2 - Q.d ^ 2) ^ 2 := by
    rw [hX, hY, K_eq]
    linear_combination (64 * Q.R ^ 4 * Real.sin (Q.α + Q.γ) ^ 2 * Real.sin (Q.β + Q.γ) ^ 2) * pyth
  linarith

/-- Each of `s − a, s − b, s − c, s − d` is positive: any side is shorter than the other three
together. -/
theorem s_sub_pos :
    0 < Q.s - Q.a ∧ 0 < Q.s - Q.b ∧ 0 < Q.s - Q.c ∧ 0 < Q.s - Q.d := by
  have hs := Q.arcs_sum
  have := Q.α_pos; have := Q.β_pos; have := Q.γ_pos; have := Q.δ_pos
  have hR := Q.hR
  have key : ∀ x y z w : ℝ, 0 < x → 0 < y → 0 < z → 0 < w → x + y + z + w = π →
      Real.sin x < Real.sin y + Real.sin z + Real.sin w := by
    intro x y z w hx hy hz hw h
    have hx' : x = π - (y + z + w) := by linarith
    rw [hx', Real.sin_pi_sub]
    exact sin_add_three_lt hy hz hw (by linarith)
  have ha := key _ _ _ _ Q.α_pos Q.β_pos Q.γ_pos Q.δ_pos hs
  have hb := key _ _ _ _ Q.β_pos Q.α_pos Q.γ_pos Q.δ_pos (by linarith)
  have hc := key _ _ _ _ Q.γ_pos Q.α_pos Q.β_pos Q.δ_pos (by linarith)
  have hd := key _ _ _ _ Q.δ_pos Q.α_pos Q.β_pos Q.γ_pos (by linarith)
  simp only [s]
  rw [a_eq, b_eq, c_eq, d_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Parameśvara's rule, squared.**
`16 R² (s − a)(s − b)(s − c)(s − d) = (ab + cd)(ac + bd)(ad + bc)`. -/
theorem paramesvara :
    16 * Q.R ^ 2 * ((Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d)) =
      (Q.a * Q.b + Q.c * Q.d) * (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) := by
  obtain ⟨h1, h2, h3⟩ := Q.three_sums
  rw [← brahmagupta, K_eq, h1, h2, h3]
  ring

/-- **Parameśvara's rule.** The radius of the circle through the four corners is
`R = ¼ √((ab + cd)(ac + bd)(ad + bc) / ((s − a)(s − b)(s − c)(s − d)))`. -/
theorem paramesvara_radius :
    Q.R = (1 / 4) * √((Q.a * Q.b + Q.c * Q.d) * (Q.a * Q.c + Q.b * Q.d) *
      (Q.a * Q.d + Q.b * Q.c) / ((Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d))) := by
  obtain ⟨ha, hb, hc, hd⟩ := Q.s_sub_pos
  have hY : 0 < (Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d) := by positivity
  rw [← paramesvara, mul_div_assoc, div_self hY.ne', mul_one,
    show 16 * Q.R ^ 2 = (4 * Q.R) ^ 2 by ring, Real.sqrt_sq (by linarith [Q.hR])]
  ring

/-- **Area and radius.** `(4KR)² = (ab + cd)(ac + bd)(ad + bc)`: Parameśvara's rule as
`R = √((ab+cd)(ac+bd)(ad+bc)) / 4K`. -/
theorem four_area_radius :
    (4 * Q.K * Q.R) ^ 2 =
      (Q.a * Q.b + Q.c * Q.d) * (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) := by
  rw [← paramesvara, ← brahmagupta]
  ring

end CyclicQuad

end

end Yukti.Paramesvara
