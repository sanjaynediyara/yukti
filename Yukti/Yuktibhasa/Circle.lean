import Mathlib
import Yukti.Yuktibhasa.Sankalita

/-!
# Jyeṣṭhadeva's proof of Mādhava's series for `π/4`

This file follows the argument of the *Yuktibhāṣā* (Jyeṣṭhadeva, Malayalam, c. 1530),
chapter 6 (*paridhi-vyāsa*, "circumference and diameter"), for the series

  `π/4 = 1 − 1/3 + 1/5 − 1/7 + ⋯`,

which Mādhava of Saṅgamagrāma (c. 1340–1425) had stated and which Europe later knew as the
Gregory–Leibniz series. It is proved here without Mathlib's own proof of the series: the proof
does not use `Real.tendsto_sum_pi_div_four` or `Real.hasSum_arctan` (`tools/Depends.lean`
checks this). What it does take from Mathlib: the circle in Mathlib's language (`arctan`, `sin`,
`cos` and their basic identities, such as the subtraction formula for `sin`, the addition
formula for `arctan` and `arctan 1 = π/4`); the monotonicity of `arctan` and three inequalities,
`sin θ ≤ θ`, `θ − sin θ ≤ θ³/6` and `arctan z ≤ z` (an arc is no longer than the piece of tangent
it stands on); and the handling of limits. Mathlib proves the first of the three inequalities
from a Taylor bound and the other two with derivatives, where the *Yuktibhāṣā* simply treats a
very small arc as equal to its half-chord. The sums of powers come from
`Yukti.Yuktibhasa.Sankalita`.

## The argument, step by step

Take a circle of radius `1` and the square around it. Look at one-eighth of the circle: the
arc from the east point up to the corner direction. On the side of the square that touches the
circle at the east point, mark `n` equal pieces, at the points `xᵢ = i/n`.

1. **Hypotenuses (*karṇa*).** Join the centre to each mark. The line to the `i`-th mark is the
   hypotenuse `kᵢ = √(1 + xᵢ²)`, and it cuts the arc at angle `θᵢ = arctan xᵢ`. The last mark is
   the corner, at angle `π/4`. So the eighth of the circle is the sum of the `n` small arcs
   between consecutive hypotenuses: `quarter_arc_eq_sum`.
2. **Each small arc.** The half-chord (*jyā*, sine) of the small arc
   between `kᵢ` and `kᵢ₊₁` is exactly `(1/n) / (kᵢ kᵢ₊₁)`: `sin_arc_piece`. (The *Yuktibhāṣā*
   gets this from two pairs of similar triangles; here it is `sin (a − b)` expanded.)
3. **Arc versus its sine.** A small arc is a little longer than its half-chord, by at most its
   cube over six, and no longer than the piece of the tangent side it stands on
   (`arc_le_tangent_piece`). Since `kᵢ ≤ kᵢ₊₁`, the factor `1/(kᵢ kᵢ₊₁)` lies between
   `1/kᵢ₊₁²` and `1/kᵢ²`. Together: the arc between the marks `x ≤ y` lies between
   `(y − x)/(1 + y²)` and `(y − x)/(1 + x²) + (y − x)³/6` (`arc_piece_bounds`).
4. **Adding up.** So `π/4` lies between the sums `L n = (1/n) ∑ 1/(1 + xᵢ₊₁²)` and
   `U n + 1/(6n²)`, `U n = (1/n) ∑ 1/(1 + xᵢ²)`, and `U n − L n = 1/(2n)`:
   `quarter_circle_bounds`. Where the *Yuktibhāṣā* treats this difference as negligible once
   `n` is very large, here it is bounded explicitly, for every `n`. (The term `1/(6n²)` is the
   cost of comparing each arc with its half-chord, as the text does. Comparing each arc with its
   tangent instead removes the term: `π/4 ≤ U n`, `quarter_le_upperSum`.)
5. **Expanding `1/kᵢ²`.** The *Yuktibhāṣā* expands `1/(1 + x²)` as `1 − x² + x⁴ − ⋯` by
   repeatedly correcting an approximation. After `m` corrections the identity is exact, with
   remainder `(−1)ᵐ x²ᵐ/(1 + x²)`: `inv_one_add_sq_expand`; the text then neglects what is left.
   (At the corner, `x = 1`, the remainder is not small for any `m` and the infinite expansion
   does not converge, so the remainder must be kept: this is the one place where the 1530
   argument has a gap that a modern proof must fill. Lean keeps it and bounds its sum,
   `remainderSum_bounds`.)
6. **Sums of powers.** Each term becomes `(1/n) ∑ ((i+1)/n)²ᵏ = saṅkalita / n²ᵏ⁺¹`, which
   lies within `1/n` of `1/(2k+1)` (`Yukti.Yuktibhasa.sankalita_div_bounds`, proved there by a
   modern route rather than the text's).
7. **Conclusion.** For every `n ≥ 1` and `m` we get explicit bounds
   (`jyesthadeva_effective`), and letting `n → ∞`:
   `0 ≤ (−1)ᵐ (π/4 − (1 − 1/3 + ⋯ ± 1/(2m−1))) ≤ 1/(2m+1)` (`madhava_remainder`).
   Hence the series converges to `π/4` (`madhava_leibniz_jyesthadeva`).

The bound in step 7 says more than convergence: the error after `m` terms has the sign of the
next term and is no larger than it. That is the starting point of Mādhava's correction terms
(`Yukti.Madhava.Correction`).
-/

namespace Yukti.Yuktibhasa

open Real Finset Filter Topology

noncomputable section

/-- The *karṇa* (hypotenuse) from the centre of a unit circle to the point at height `x` on the
tangent side of the square: `√(1 + x²)`. -/
def karna (x : ℝ) : ℝ := √(1 + x ^ 2)

/-- Mādhava's partial sum `1 − 1/3 + 1/5 − ⋯` with `m` terms. -/
def madhavaSum (m : ℕ) : ℝ := ∑ k ∈ range m, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

/-- The lower sum `L n = (1/n) ∑_{i=1}^{n} 1/(1 + (i/n)²)`: each small arc replaced by
`(1/n)/k²`, using the *outer* hypotenuse. -/
def lowerSum (n : ℕ) : ℝ := ∑ i ∈ range n, (1 / (n : ℝ)) * (1 / (1 + (((i : ℝ) + 1) / n) ^ 2))

/-- The upper sum `U n = (1/n) ∑_{i=0}^{n-1} 1/(1 + (i/n)²)`: each small arc replaced by
`(1/n)/k²`, using the *inner* hypotenuse. -/
def upperSum (n : ℕ) : ℝ := ∑ i ∈ range n, (1 / (n : ℝ)) * (1 / (1 + ((i : ℝ) / n) ^ 2))

/-! ### Steps 1–3: one small arc -/

/-- **Step 2 (each small arc).** The sine of the small arc between the hypotenuses to `x`
and to `y` is `(y − x) / (kₓ · k_y)`. With `y − x = 1/n` this is the *Yuktibhāṣā*'s
`(1/n)/(kᵢ kᵢ₊₁)`. The text derives it from two pairs of similar triangles; the proof here
instead expands `sin (a − b)`, using `sin (arctan x) = x/√(1 + x²)` and
`cos (arctan x) = 1/√(1 + x²)`. -/
theorem sin_arc_piece (x y : ℝ) :
    sin (arctan y - arctan x) = (y - x) / (karna x * karna y) := by
  unfold karna
  rw [sin_sub, sin_arctan, cos_arctan, sin_arctan, cos_arctan]
  have hx : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hy : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- A small arc is no longer than the piece of the tangent it stands on:
for `0 ≤ x ≤ y`, `arctan y − arctan x ≤ y − x`. -/
theorem arc_le_tangent_piece {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    arctan y - arctan x ≤ y - x := by
  have hmul : y * -x < 1 := by nlinarith
  have h := arctan_add hmul
  rw [arctan_neg] at h
  rw [sub_eq_add_neg, h]
  have hden : 0 < 1 - y * -x := by nlinarith
  have hz : 0 ≤ (y + -x) / (1 - y * -x) := div_nonneg (by linarith) hden.le
  calc arctan ((y + -x) / (1 - y * -x)) ≤ (y + -x) / (1 - y * -x) := arctan_le_self hz
    _ ≤ y - x := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_nonneg (mul_nonneg hx (hx.trans hxy)) (sub_nonneg.mpr hxy)]

/-- A sharper comparison: the small arc `Δ = arctan y − arctan x` is at most its own tangent,
`tan Δ = (y − x)/(1 + xy)`, so for `0 ≤ x ≤ y`, `arctan y − arctan x ≤ (y − x)/(1 + x²)`. -/
theorem arc_le_tangent {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    arctan y - arctan x ≤ (y - x) / (1 + x ^ 2) := by
  have hmul : y * -x < 1 := by nlinarith
  have h := arctan_add hmul
  rw [arctan_neg] at h
  rw [sub_eq_add_neg, h]
  have hden : 0 < 1 - y * -x := by nlinarith
  have hz : 0 ≤ (y + -x) / (1 - y * -x) := div_nonneg (by linarith) hden.le
  calc arctan ((y + -x) / (1 - y * -x)) ≤ (y + -x) / (1 - y * -x) := arctan_le_self hz
    _ ≤ (y - x) / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ hden (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hxy)]

/-- Since the hypotenuses grow, `1/k_y² ≤ 1/(kₓ k_y) ≤ 1/kₓ²` for `0 ≤ x ≤ y`. -/
theorem karna_bracket {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    1 / (1 + y ^ 2) ≤ 1 / (karna x * karna y) ∧ 1 / (karna x * karna y) ≤ 1 / (1 + x ^ 2) := by
  unfold karna
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hsx := Real.sq_sqrt h1.le
  have hsy := Real.sq_sqrt h2.le
  have hle : √(1 + x ^ 2) ≤ √(1 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hpx : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr h1
  have hpy : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr h2
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · apply one_div_le_one_div_of_le h1
    nlinarith

/-! ### §6.3.2: replacing the product of two hypotenuses

The *Yuktibhāṣā*, §6.3.2 (Sarma et al., 2008, p. 53): the divisor of each Rsine is the product of
two neighbouring hypotenuses, so all the divisors differ. "It is possible to take the product of
the two hypotenuse-lines as half the sum of their squares, since they are practically the same.
… divide the dividend separately by the squares of the two hypotenuse-lines, add the results
obtained and halve them. The result of dividing by half the sum of the squares would be equal to
this."

So the text makes two replacements: `kᵢ kᵢ₊₁ ↦ (kᵢ² + kᵢ₊₁²)/2`, and then "divide by the half-sum"
`↦` "divide by each square and average". Lean shows how they sit: the true sum
of Rsines lies **between** the two versions (`yb632_bracket`), the two versions differ by at most
`1/n²` (`yb632_close`), and the second version is exactly the average of the two endpoint sums,
`(L n + U n)/2`: the trapezoid rule (`avgQuotSum_eq`). -/

/-- The sum of the Rsines of the small arcs, exactly: `∑ (1/n) / (kᵢ kᵢ₊₁)`. -/
def jyardhaSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 / (n : ℝ)) / (karna ((i : ℝ) / n) * karna (((i : ℝ) + 1) / n))

/-- §6.3.2, first replacement: divide by half the sum of the two squares. -/
def halfSumSqSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 / (n : ℝ)) / ((karna ((i : ℝ) / n) ^ 2 + karna (((i : ℝ) + 1) / n) ^ 2) / 2)

/-- §6.3.2, second form: divide by each square separately, add, and halve. -/
def avgQuotSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((1 / (n : ℝ)) / karna ((i : ℝ) / n) ^ 2 +
    (1 / (n : ℝ)) / karna (((i : ℝ) + 1) / n) ^ 2) / 2

lemma karna_sq (x : ℝ) : karna x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)

lemma karna_pos (x : ℝ) : 0 < karna x := Real.sqrt_pos.mpr (by positivity)

/-- The product of two hypotenuses is at most half the sum of their squares. -/
theorem karna_mul_le_half_sum_sq (x y : ℝ) :
    karna x * karna y ≤ (karna x ^ 2 + karna y ^ 2) / 2 := by
  nlinarith [sq_nonneg (karna x - karna y)]

/-- "Divide separately and halve" against "divide by the half-sum", exactly: the difference is
`d (a − b)² / (2ab(a + b))`, which is never negative when `d ≥ 0`. -/
theorem avg_quot_sub_quot_avg (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (d / a + d / b) / 2 - d / ((a + b) / 2) = d * (a - b) ^ 2 / (2 * a * b * (a + b)) := by
  field_simp; ring

/-- **"Divide separately and halve" is the trapezoid rule:** it is exactly the average of the
two endpoint sums of Step 4. -/
theorem avgQuotSum_eq (n : ℕ) : avgQuotSum n = (lowerSum n + upperSum n) / 2 := by
  simp only [avgQuotSum, lowerSum, upperSum, karna_sq, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The text's two replacements bracket the true sum.** Dividing by half the sum of the squares
never gives more than the true sum of the Rsines, and dividing separately and halving never
gives less. -/
theorem yb632_bracket (n : ℕ) :
    halfSumSqSum n ≤ jyardhaSum n ∧ jyardhaSum n ≤ avgQuotSum n := by
  have hn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  constructor
  · apply Finset.sum_le_sum; intro i _
    apply div_le_div_of_nonneg_left hn (mul_pos (karna_pos _) (karna_pos _))
    exact karna_mul_le_half_sum_sq _ _
  · apply Finset.sum_le_sum; intro i _
    set p := karna ((i : ℝ) / n); set q := karna (((i : ℝ) + 1) / n)
    have hp : 0 < p := karna_pos _
    have hq : 0 < q := karna_pos _
    -- 1/(pq) ≤ (1/p² + 1/q²)/2, because (1/p − 1/q)² ≥ 0; then multiply by 1/n ≥ 0
    have key : 1 / (p * q) ≤ (1 / p ^ 2 + 1 / q ^ 2) / 2 := by
      have hsq := sq_nonneg (1 / p - 1 / q)
      have e : (1 / p - 1 / q) ^ 2 = 1 / p ^ 2 + 1 / q ^ 2 - 2 * (1 / (p * q)) := by
        field_simp; ring
      linarith
    have h1 : 1 / (n : ℝ) / (p * q) = 1 / (n : ℝ) * (1 / (p * q)) := by ring
    have h2 : (1 / (n : ℝ) / p ^ 2 + 1 / (n : ℝ) / q ^ 2) / 2 =
        1 / (n : ℝ) * ((1 / p ^ 2 + 1 / q ^ 2) / 2) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left key hn

/-- **The two replacements differ by at most `1/n²`**, so either may stand for the true sum as
`n` grows, as the text says. -/
theorem yb632_close {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ avgQuotSum n - halfSumSqSum n ∧ avgQuotSum n - halfSumSqSum n ≤ 1 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i ∈ range n,
      (((1 / (n : ℝ)) / karna ((i : ℝ) / n) ^ 2 + (1 / (n : ℝ)) / karna (((i : ℝ) + 1) / n) ^ 2) / 2
        - (1 / (n : ℝ)) / ((karna ((i : ℝ) / n) ^ 2 + karna (((i : ℝ) + 1) / n) ^ 2) / 2))
      ∈ Set.Icc 0 (1 / (n : ℝ) ^ 3) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.mp hi; exact_mod_cast this
    rw [karna_sq, karna_sq]
    set a := 1 + ((i : ℝ) / n) ^ 2; set b := 1 + (((i : ℝ) + 1) / n) ^ 2
    have ha : 1 ≤ a := by simp only [a]; nlinarith [sq_nonneg ((i : ℝ) / n)]
    have hb : 1 ≤ b := by simp only [b]; nlinarith [sq_nonneg (((i : ℝ) + 1) / n)]
    rw [avg_quot_sub_quot_avg _ (by linarith) (by linarith)]
    have hab : b - a = (2 * (i : ℝ) + 1) / (n : ℝ) ^ 2 := by
      simp only [a, b]; field_simp; ring
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hdiff : (a - b) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
      have : (a - b) ^ 2 = ((2 * (i : ℝ) + 1) / (n : ℝ) ^ 2) ^ 2 := by rw [← hab]; ring
      rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 * (i : ℝ) + 1) ≤ 2 * n := by linarith
      have h3 : (2 * (i : ℝ) + 1) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [h3]
    have hden : 4 ≤ 2 * a * b * (a + b) := by nlinarith [mul_le_mul ha hb zero_le_one (by linarith)]
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      calc 1 / (n : ℝ) * (a - b) ^ 2 * (n : ℝ) ^ 3 = (a - b) ^ 2 * (n : ℝ) ^ 2 := by
            field_simp
        _ ≤ 4 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr
        _ = 4 := by field_simp
        _ ≤ 1 * (2 * a * b * (a + b)) := by linarith
  have hsub : avgQuotSum n - halfSumSqSum n = ∑ i ∈ range n,
      (((1 / (n : ℝ)) / karna ((i : ℝ) / n) ^ 2 + (1 / (n : ℝ)) / karna (((i : ℝ) + 1) / n) ^ 2) / 2
        - (1 / (n : ℝ)) / ((karna ((i : ℝ) / n) ^ 2 + karna (((i : ℝ) + 1) / n) ^ 2) / 2)) := by
    simp only [avgQuotSum, halfSumSqSum, Finset.sum_sub_distrib]
  rw [hsub]
  constructor
  · exact Finset.sum_nonneg fun i hi => (hterm i hi).1
  · calc _ ≤ ∑ _i ∈ range n, 1 / (n : ℝ) ^ 3 := Finset.sum_le_sum fun i hi => (hterm i hi).2
      _ = 1 / (n : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- **Step 3 (arc against half-chord).** For `0 ≤ x ≤ y`, the small arc `Δ = arctan y − arctan x`
satisfies `(y − x)/(1 + y²) ≤ Δ ≤ (y − x)/(1 + x²) + (y − x)³/6`. -/
theorem arc_piece_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / (1 + y ^ 2) ≤ arctan y - arctan x ∧
      arctan y - arctan x ≤ (y - x) / (1 + x ^ 2) + (y - x) ^ 3 / 6 := by
  set Δ := arctan y - arctan x with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (arctan_mono hxy)
  have hΔle : Δ ≤ y - x := arc_le_tangent_piece hx hxy
  have hs := sin_arc_piece x y
  rw [← hΔ] at hs
  have hbr := karna_bracket hx hxy
  have hyx : 0 ≤ y - x := by linarith
  have hsin_lo : (y - x) / (1 + y ^ 2) ≤ sin Δ := by
    rw [hs, div_eq_mul_one_div (y - x) (1 + y ^ 2), div_eq_mul_one_div (y - x)]
    exact mul_le_mul_of_nonneg_left hbr.1 hyx
  have hsin_hi : sin Δ ≤ (y - x) / (1 + x ^ 2) := by
    rw [hs, div_eq_mul_one_div (y - x) (1 + x ^ 2), div_eq_mul_one_div (y - x)]
    exact mul_le_mul_of_nonneg_left hbr.2 hyx
  constructor
  · exact hsin_lo.trans (sin_le hΔ0)
  · have hcube := abs_sub_sin_le Δ
    rw [abs_of_nonneg hΔ0] at hcube
    have h1 : Δ - sin Δ ≤ Δ ^ 3 / 6 := (le_abs_self _).trans hcube
    have h2 : Δ ^ 3 ≤ (y - x) ^ 3 := pow_le_pow_left₀ hΔ0 hΔle 3
    linarith

/-! ### Steps 1 and 4: the whole arc, and adding up the pieces

In the names below, `quarter` means `π/4`, a quarter of `π`; the arc itself is an eighth of the
circle. -/

lemma point_succ_sub (n i : ℕ) (hn : (n : ℝ) ≠ 0) :
    ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by
  field_simp
  ring

/-- **Step 1.** The eighth of the circle, `π/4`, is the sum of the `n` small arcs cut off by the
hypotenuses to the marks `i/n`. -/
theorem quarter_arc_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    π / 4 = ∑ i ∈ range n, (arctan (((i : ℝ) + 1) / n) - arctan ((i : ℝ) / n)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := Finset.sum_range_sub (fun i : ℕ => arctan ((i : ℝ) / n)) n
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, div_self hn', arctan_one, Nat.cast_zero, zero_div, arctan_zero, sub_zero]

/-- **Step 4.** For every `n ≥ 1`, `π/4` lies between the lower sum and the upper sum plus
`1/(6n²)`: `L n ≤ π/4 ≤ U n + 1/(6n²)`. -/
theorem quarter_circle_bounds {n : ℕ} (hn : 1 ≤ n) :
    lowerSum n ≤ π / 4 ∧ π / 4 ≤ upperSum n + 1 / (6 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  rw [quarter_arc_eq_sum hn]
  have piece := fun (i : ℕ) => arc_piece_bounds (x := (i : ℝ) / n) (y := ((i : ℝ) + 1) / n)
    (by positivity) (by gcongr; linarith)
  constructor
  · unfold lowerSum
    apply sum_le_sum
    intro i _
    have := (piece i).1
    rw [point_succ_sub n i hn'] at this
    calc 1 / (n : ℝ) * (1 / (1 + (((i : ℝ) + 1) / n) ^ 2))
        = 1 / n / (1 + (((i : ℝ) + 1) / n) ^ 2) := by ring
      _ ≤ _ := this
  · unfold upperSum
    calc ∑ i ∈ range n, (arctan (((i : ℝ) + 1) / n) - arctan ((i : ℝ) / n))
        ≤ ∑ i ∈ range n, (1 / (n : ℝ) * (1 / (1 + ((i : ℝ) / n) ^ 2)) + (1 / (n : ℝ)) ^ 3 / 6) := by
          apply sum_le_sum
          intro i _
          have := (piece i).2
          rw [point_succ_sub n i hn'] at this
          calc arctan (((i : ℝ) + 1) / n) - arctan ((i : ℝ) / n)
              ≤ 1 / n / (1 + ((i : ℝ) / n) ^ 2) + (1 / (n : ℝ)) ^ 3 / 6 := this
            _ = _ := by ring
      _ = ∑ i ∈ range n, 1 / (n : ℝ) * (1 / (1 + ((i : ℝ) / n) ^ 2))
            + 1 / (6 * (n : ℝ) ^ 2) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          congr 1
          field_simp

/-- Comparing each small arc with its tangent (`arc_le_tangent`) rather than with its half-chord
gives the upper bound with no extra term: `π/4 ≤ U n` for every `n ≥ 1`. -/
theorem quarter_le_upperSum {n : ℕ} (hn : 1 ≤ n) : π / 4 ≤ upperSum n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [quarter_arc_eq_sum hn]
  unfold upperSum
  apply sum_le_sum
  intro i _
  have h := arc_le_tangent (x := (i : ℝ) / n) (y := ((i : ℝ) + 1) / n)
    (by positivity) (by gcongr; linarith)
  rw [point_succ_sub n i hn'] at h
  calc arctan (((i : ℝ) + 1) / n) - arctan ((i : ℝ) / n)
      ≤ 1 / n / (1 + ((i : ℝ) / n) ^ 2) := h
    _ = 1 / (n : ℝ) * (1 / (1 + ((i : ℝ) / n) ^ 2)) := by ring

/-- The upper and lower sums differ by exactly `1/(2n)` (the sums telescope:
`(1/n)(1/(1+0²) − 1/(1+1²))`). -/
theorem upperSum_sub_lowerSum {n : ℕ} (hn : 1 ≤ n) :
    upperSum n - lowerSum n = 1 / (2 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold upperSum lowerSum
  rw [← sum_sub_distrib]
  have h := Finset.sum_range_sub' (fun i : ℕ => 1 / (n : ℝ) * (1 / (1 + ((i : ℝ) / n) ^ 2))) n
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, div_self hn', Nat.cast_zero, zero_div]
  field_simp
  norm_num

/-- For every `n ≥ 1`: `L n ≤ π/4 ≤ L n + 1/(2n) + 1/(6n²)`. -/
theorem quarter_circle_lowerSum {n : ℕ} (hn : 1 ≤ n) :
    lowerSum n ≤ π / 4 ∧ π / 4 ≤ lowerSum n + 1 / (2 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) := by
  have h := quarter_circle_bounds hn
  have h2 := upperSum_sub_lowerSum hn
  exact ⟨h.1, by linarith [h.2]⟩

/-! ### Steps 5–6: expanding and summing powers -/

/-- **Step 5.** `1/(1 + t²) = 1 − t² + t⁴ − ⋯ ± t²⁽ᵐ⁻¹⁾ + (−1)ᵐ t²ᵐ/(1 + t²)`, exactly, for every
`m`. -/
theorem inv_one_add_sq_expand (t : ℝ) (m : ℕ) :
    1 / (1 + t ^ 2) =
      ∑ k ∈ range m, (-1 : ℝ) ^ k * t ^ (2 * k) + (-1 : ℝ) ^ m * (t ^ (2 * m) / (1 + t ^ 2)) := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    field_simp
    ring

/-- `P k n = (1/n) ∑_{i=1}^{n} (i/n)²ᵏ = saṅkalita(2k, n) / n²ᵏ⁺¹`. -/
def powerMean (k n : ℕ) : ℝ := sankalita (2 * k) n / (n : ℝ) ^ (2 * k + 1)

/-- The remainder of step 5, summed: `ρ m n = (1/n) ∑ (i/n)²ᵐ/(1 + (i/n)²)`. -/
def remainderSum (m n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 / (n : ℝ)) * ((((i : ℝ) + 1) / n) ^ (2 * m) / (1 + (((i : ℝ) + 1) / n) ^ 2))

lemma sum_pow_eq_powerMean (k n : ℕ) :
    ∑ i ∈ range n, (1 / (n : ℝ)) * (((i : ℝ) + 1) / n) ^ (2 * k) = powerMean k n := by
  unfold powerMean sankalita
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow, pow_succ]
  ring

/-- The lower sum, expanded: `L n = ∑_{k<m} (−1)ᵏ P k n + (−1)ᵐ ρ m n`. -/
theorem lowerSum_expand (m n : ℕ) :
    lowerSum n = ∑ k ∈ range m, (-1 : ℝ) ^ k * powerMean k n + (-1 : ℝ) ^ m * remainderSum m n := by
  simp_rw [← sum_pow_eq_powerMean]
  unfold lowerSum remainderSum
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inv_one_add_sq_expand _ m, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    ring
  · ring

/-- **Step 6.** For `n ≥ 1`, `1/(2k+1) ≤ P k n ≤ 1/(2k+1) + 1/n`. -/
theorem powerMean_bounds (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (k : ℝ) + 1) ≤ powerMean k n ∧ powerMean k n ≤ 1 / (2 * (k : ℝ) + 1) + 1 / n := by
  have h := sankalita_div_bounds (2 * k) hn
  unfold powerMean
  push_cast at h
  exact h

/-- The remainder sum is between `0` and `P m n`. -/
theorem remainderSum_bounds (m n : ℕ) :
    0 ≤ remainderSum m n ∧ remainderSum m n ≤ powerMean m n := by
  rw [← sum_pow_eq_powerMean]
  unfold remainderSum
  constructor
  · apply sum_nonneg
    intro i _
    positivity
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg (((i : ℝ) + 1) / n)]

/-! ### Step 7: the conclusion -/

/-- **Jyeṣṭhadeva's argument with explicit error.** For every `m` and every number of divisions
`n ≥ 1`:
`−(m+1)/n ≤ (−1)ᵐ (π/4 − (1 − 1/3 + ⋯ ± 1/(2m−1))) ≤ 1/(2m+1) + (m+2)/n`. -/
theorem jyesthadeva_effective (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    -((m : ℝ) + 1) / n ≤ (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ∧
      (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ≤ 1 / (2 * (m : ℝ) + 1) + ((m : ℝ) + 2) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- A = π/4 − L n
  have hq := quarter_circle_lowerSum hn
  have hA : |π / 4 - lowerSum n| ≤ 1 / n := by
    rw [abs_le]
    have h6 : 1 / (6 * (n : ℝ) ^ 2) ≤ 1 / (6 * n) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have e : 1 / (2 * (n : ℝ)) + 1 / (6 * n) ≤ 1 / n := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hn0]
      nlinarith
    constructor <;> linarith [hq.1, hq.2]
  -- B = ∑ (−1)ᵏ (P k n − 1/(2k+1))
  set B := ∑ k ∈ range m, (-1 : ℝ) ^ k * (powerMean k n - 1 / (2 * (k : ℝ) + 1)) with hBdef
  have hB : |B| ≤ (m : ℝ) / n := by
    calc |B| ≤ ∑ k ∈ range m, |(-1 : ℝ) ^ k * (powerMean k n - 1 / (2 * (k : ℝ) + 1))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range m, 1 / (n : ℝ) := by
          apply sum_le_sum
          intro k _
          rw [abs_mul, abs_neg_one_pow, one_mul, abs_le]
          have := powerMean_bounds k hn
          constructor <;> nlinarith [one_div_pos.mpr hn0]
      _ = (m : ℝ) / n := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the identity
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hS : madhavaSum m = ∑ k ∈ range m, (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1)) := by
    unfold madhavaSum
    refine sum_congr rfl fun k _ => ?_
    ring
  have hid : (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) =
      (-1 : ℝ) ^ m * (π / 4 - lowerSum n) + (-1 : ℝ) ^ m * B + remainderSum m n := by
    have hL := lowerSum_expand m n
    have hB' : B = ∑ k ∈ range m, (-1 : ℝ) ^ k * powerMean k n - madhavaSum m := by
      rw [hBdef, hS, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [hB', hL]
    linear_combination (remainderSum m n) * hsq
  have hAm : |(-1 : ℝ) ^ m * (π / 4 - lowerSum n)| ≤ 1 / n := by
    rwa [abs_mul, abs_neg_one_pow, one_mul]
  have hBm : |(-1 : ℝ) ^ m * B| ≤ (m : ℝ) / n := by
    rwa [abs_mul, abs_neg_one_pow, one_mul]
  have hρ := remainderSum_bounds m n
  have hP := powerMean_bounds m hn
  rw [abs_le] at hAm hBm
  rw [hid]
  constructor
  · have : -((m : ℝ) + 1) / n = -(1 / n) - (m : ℝ) / n := by ring
    rw [this]
    linarith [hAm.1, hBm.1, hρ.1]
  · have : 1 / (2 * (m : ℝ) + 1) + ((m : ℝ) + 2) / n =
        1 / n + (m : ℝ) / n + (1 / (2 * (m : ℝ) + 1) + 1 / n) := by ring
    rw [this]
    linarith [hAm.2, hBm.2, hρ.2, hP.2]

/-- **Mādhava's remainder.** After `m` terms of `1 − 1/3 + 1/5 − ⋯`, what is left of `π/4`
has the sign of the next term, `(−1)ᵐ`, and is no bigger than it, `1/(2m+1)`:
`0 ≤ (−1)ᵐ (π/4 − Sₘ) ≤ 1/(2m+1)`. Proved by Jyeṣṭhadeva's argument, letting the number of
divisions of the side grow without bound. -/
theorem madhava_remainder (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ∧
      (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ≤ 1 / (2 * (m : ℝ) + 1) := by
  constructor
  · refine le_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (-((m : ℝ) + 1))) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (jyesthadeva_effective m hn).1
  · have h : Tendsto (fun n : ℕ => 1 / (2 * (m : ℝ) + 1) + ((m : ℝ) + 2) / n) atTop
        (𝓝 (1 / (2 * (m : ℝ) + 1) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at h
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (jyesthadeva_effective m hn).2

/-- **The error after `m` terms is at most `1/(2m+1)`:**
`|π/4 − (1 − 1/3 + ⋯ ± 1/(2m−1))| ≤ 1/(2m+1)`. -/
theorem abs_pi_div_four_sub_madhavaSum_le (m : ℕ) :
    |π / 4 - madhavaSum m| ≤ 1 / (2 * (m : ℝ) + 1) := by
  have h := madhava_remainder m
  have e : |π / 4 - madhavaSum m| = |(-1 : ℝ) ^ m * (π / 4 - madhavaSum m)| := by
    rw [abs_mul, abs_neg_one_pow, one_mul]
  rw [e, abs_of_nonneg h.1]
  exact h.2

/-- **Mādhava's series for `π/4`, by Jyeṣṭhadeva's proof.**
`1 − 1/3 + 1/5 − 1/7 + ⋯ = π/4`: the partial sums tend to `π/4`.
This is proved here by the steps above, from Mathlib's facts about `sin`, `cos` and `arctan`
(listed in the file header) and from sums of powers, without Mathlib's
`Real.tendsto_sum_pi_div_four`, whose statement it repeats exactly, as an `example` in this file
checks. -/
theorem madhava_leibniz_jyesthadeva :
    Tendsto (fun m : ℕ => ∑ k ∈ range m, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) atTop (𝓝 (π / 4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.norm_eq_abs, abs_sub_comm]
  calc |π / 4 - madhavaSum m| ≤ 1 / (2 * (m : ℝ) + 1) := abs_pi_div_four_sub_madhavaSum_le m
    _ ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The theorem above has exactly the statement of Mathlib's `Real.tendsto_sum_pi_div_four`
(proved there by Abel's theorem on the arctangent series): the two proofs agree. -/
example : Tendsto (fun k => ∑ i ∈ range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop (𝓝 (π / 4)) :=
  madhava_leibniz_jyesthadeva

end

end Yukti.Yuktibhasa
