import Mathlib

/-!
# Mādhava's series for the arc, and two series for `π`

**The arc from the sine.** The Kerala texts give the arc of a circle from its sine (*jyā*) and
cosine (*koṭi*). Jyeṣṭhadeva's *Yuktibhāṣā* (Malayalam, c. 1530) states it in words: the first
term is the product of the given sine and the radius, divided by the cosine; each later term
multiplies by the square of the sine and divides by the square of the cosine, and is divided in
turn by `3, 5, 7, …`; the terms are added and subtracted alternately. The same rule is in the
*Yuktidīpikā* commentary on Nīlakaṇṭha's *Tantrasaṅgraha* (verses 2.206–2.209). In modern
notation it is the arctangent series, which Europe met with James Gregory in 1671:

  `R θ = R · (jyā/koṭi) − R · (jyā/koṭi)³/3 + R · (jyā/koṭi)⁵/5 − ⋯`  for `|θ| < π/4`.

The series itself is not derived in this file: `madhava_arctan` is Mathlib's
`Real.hasSum_arctan`, restated, and the arc rule and the `√12` results below rest on it. The
*Yuktibhāṣā*'s argument is followed only for the case `π/4`, in `Yukti.Yuktibhasa.Circle`.

**The `√12` series.** Putting `jyā/koṭi = 1/√3` (the arc of `30°`) gives

  `π = √12 · (1 − 1/(3·3) + 1/(5·3²) − 1/(7·3³) + ⋯)`,

which converges fast: each term gains about half a decimal digit. The often-repeated statement
is that Mādhava used its first 21 terms to get `π` to 11 decimal places, `3.14159265359`. The
theorems here make that precise. Twenty-one terms exceed `π` by between `5.8 × 10⁻¹²` and
`5.9 × 10⁻¹²`, just over half a unit in the eleventh place, so the 21-term sum rounds to
`3.14159265360`. Twenty-two terms round to Mādhava's `3.14159265359`, as does `π` itself.

**Nīlakaṇṭha's series.** The series known by the name of Nīlakaṇṭha Somayājī (1444–1544) is

  `π = 3 + 4/(2·3·4) − 4/(4·5·6) + 4/(6·7·8) − ⋯`.

It is proved here from the series `π/4 = 1 − 1/3 + 1/5 − ⋯` (Mathlib's
`Real.tendsto_sum_pi_div_four`), by splitting each term:
`4/(x(x+1)(x+2)) = 2/x − 4/(x+1) + 2/(x+2)`. Since `(2k+2)(2k+3)(2k+4) = (2k+3)³ − (2k+3)`, it is
term by term four times the cube series of the *Yuktidīpikā*, ch. II, v. 290,
`π/4 = 3/4 + 1/(3³−3) − 1/(5³−5) + ⋯` (`Yukti.Madhava.series_cube`).
-/

open Real Finset Filter Topology

namespace Yukti.Madhava

/-! ## The arc from the sine and the cosine -/

/-- **Mādhava's arctangent series.** For `|x| < 1`,
`arctan x = x − x³/3 + x⁵/5 − ⋯`. This is Mathlib's `Real.hasSum_arctan`, restated; the
*Yuktibhāṣā*'s derivation of the series is not formalised here. -/
theorem madhava_arctan {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)) (arctan x) := by
  have := Real.hasSum_arctan (x := x) (by simpa [Real.norm_eq_abs] using hx)
  simpa using this

/-- For an arc of less than `45°`, the tangent lies strictly between `−1` and `1`. -/
theorem abs_tan_lt_one {θ : ℝ} (hθ : |θ| < π / 4) : |tan θ| < 1 := by
  rw [abs_lt] at hθ ⊢
  have hpi := pi_pos
  have h1 : -(π / 2) < θ := by linarith
  have h2 : θ < π / 2 := by linarith
  constructor
  · rw [← arctan_lt_arctan_iff, arctan_tan h1 h2, arctan_neg, arctan_one]; linarith
  · rw [← arctan_lt_arctan_iff, arctan_tan h1 h2, arctan_one]; linarith

/-- **The arc from the sine and the cosine** (*Yuktibhāṣā*, chapter 6). For a circle of radius
`R ≠ 0` and an arc `θ` (in radians) of less than `45°`, with *jyā* `= R sin θ` and
*koṭi* `= R cos θ`,

  `R θ = R·jyā/koṭi − R·jyā³/(3·koṭi³) + R·jyā⁵/(5·koṭi⁵) − ⋯`.

Proved from Mathlib's arctangent series (`madhava_arctan`) by putting `x = tan θ`; the
*Yuktibhāṣā*'s own argument is followed only for `π/4`, in `Yukti.Yuktibhasa.Circle`. -/
theorem madhava_arc {R θ : ℝ} (hR : R ≠ 0) (hθ : |θ| < π / 4) :
    HasSum (fun k : ℕ => (-1) ^ k * (R * (R * sin θ) ^ (2 * k + 1) /
      ((2 * k + 1) * (R * cos θ) ^ (2 * k + 1)))) (R * θ) := by
  have hpi := pi_pos
  have hθ' := abs_lt.1 hθ
  have hcos : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h := (madhava_arctan (abs_tan_lt_one hθ)).mul_left R
  rw [arctan_tan (by linarith) (by linarith)] at h
  convert h using 1
  funext k
  rw [tan_eq_sin_div_cos, mul_pow, mul_pow, div_pow]
  field_simp

/-! ## The `√12` series -/

/-- The `k`-th term of the `√12` series, without the factor `√12`: `(−1)ᵏ/((2k+1)·3ᵏ)`. -/
noncomputable def sqrt12Term (k : ℕ) : ℝ := (-1) ^ k / ((2 * k + 1) * 3 ^ k)

/-- The sum of the first `m` terms of the `√12` series. -/
noncomputable def sqrt12Sum (m : ℕ) : ℝ := ∑ k ∈ range m, √12 * sqrt12Term k

theorem sqrt12_eq : √12 = 2 * √3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- **The `√12` series.** `π = √12 · (1 − 1/(3·3) + 1/(5·3²) − 1/(7·3³) + ⋯)`. -/
theorem sqrt12_hasSum : HasSum (fun k : ℕ => √12 * sqrt12Term k) π := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlt : |(√3)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 h3), inv_lt_one₀ h3, Real.lt_sqrt (by norm_num)]; norm_num
  have h := (madhava_arctan hlt).mul_left 6
  rw [arctan_inv_sqrt_three, show 6 * (π / 6) = π by ring] at h
  convert h using 1
  funext k
  unfold sqrt12Term
  have key : (√3)⁻¹ ^ (2 * k + 1) = (√3)⁻¹ * (3 ^ k)⁻¹ := by
    rw [pow_succ, pow_mul, inv_pow (√3) 2, Real.sq_sqrt (by norm_num), inv_pow, mul_comm]
  rw [sqrt12_eq, key]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The magnitudes `1/((2k+1)·3ᵏ)` of the terms. -/
noncomputable def sqrt12Mag (k : ℕ) : ℝ := 1 / ((2 * k + 1) * 3 ^ k)

theorem sqrt12Mag_anti : Antitone sqrt12Mag := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold sqrt12Mag
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  rw [pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k, (k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- The partial sums of the series without `√12` tend to `π/√12`. -/
theorem sqrt12_tendsto :
    Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * sqrt12Mag i) atTop (𝓝 (π / √12)) := by
  have h12 : √12 ≠ 0 := by positivity
  have h := (sqrt12_hasSum.mul_left (√12)⁻¹).tendsto_sum_nat
  convert h using 2 with n
  · apply sum_congr rfl; intro i _
    unfold sqrt12Mag sqrt12Term; field_simp
  · field_simp

theorem sqrt12Sum_eq (m : ℕ) :
    sqrt12Sum m = √12 * ∑ i ∈ range m, (-1) ^ i * sqrt12Mag i := by
  unfold sqrt12Sum sqrt12Term sqrt12Mag
  rw [mul_sum]; apply sum_congr rfl; intro i _; field_simp

/-- The sum without `√12` lies between its 30-term and 31-term partial sums. -/
theorem sqrt12_bracket :
    ∑ i ∈ range 30, (-1) ^ i * sqrt12Mag i ≤ π / √12 ∧
      π / √12 ≤ ∑ i ∈ range 31, (-1) ^ i * sqrt12Mag i :=
  ⟨sqrt12Mag_anti.alternating_series_le_tendsto sqrt12_tendsto 15,
    sqrt12Mag_anti.tendsto_le_alternating_series sqrt12_tendsto 15⟩

theorem sqrt12_lo : (3.46410161513775 : ℝ) < √12 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt12_hi : √12 < (3.46410161513776 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Twenty-one terms of the `√12` series.** Their sum exceeds `π` by between
`5.8 × 10⁻¹²` and `5.9 × 10⁻¹²`: more than half a unit in the eleventh decimal place. -/
theorem sqrt12_err21 :
    58 / 10 ^ 13 < sqrt12Sum 21 - π ∧ sqrt12Sum 21 - π < 59 / 10 ^ 13 := by
  have hb := sqrt12_bracket
  have h12 : (0 : ℝ) < √12 := by positivity
  have hpi : π = √12 * (π / √12) := by field_simp
  rw [sqrt12Sum_eq, hpi, ← mul_sub]
  set l := π / √12
  have e21 : ∑ i ∈ range 21, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 21, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  have e30 : ∑ i ∈ range 30, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 30, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  have e31 : ∑ i ∈ range 31, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 31, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  rw [e30, e31] at hb
  rw [e21]
  simp only [sum_range_succ, sum_range_zero] at hb ⊢
  norm_num at hb ⊢
  constructor
  · nlinarith [sqrt12_lo, sqrt12_hi, hb.1, hb.2]
  · nlinarith [sqrt12_lo, sqrt12_hi, hb.1, hb.2]

/-- **Twenty-two terms of the `√12` series.** Their sum falls short of `π` by between
`1.8 × 10⁻¹²` and `1.9 × 10⁻¹²`. -/
theorem sqrt12_err22 :
    18 / 10 ^ 13 < π - sqrt12Sum 22 ∧ π - sqrt12Sum 22 < 19 / 10 ^ 13 := by
  have hb := sqrt12_bracket
  have h12 : (0 : ℝ) < √12 := by positivity
  have hpi : π = √12 * (π / √12) := by field_simp
  rw [sqrt12Sum_eq, hpi, ← mul_sub]
  set l := π / √12
  have e22 : ∑ i ∈ range 22, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 22, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  have e30 : ∑ i ∈ range 30, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 30, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  have e31 : ∑ i ∈ range 31, (-1 : ℝ) ^ i * sqrt12Mag i =
      ∑ i ∈ range 31, (-1 : ℝ) ^ i * (1 / ((2 * i + 1) * 3 ^ i)) := rfl
  rw [e30, e31] at hb
  rw [e22]
  simp only [sum_range_succ, sum_range_zero] at hb ⊢
  norm_num at hb ⊢
  constructor
  · nlinarith [sqrt12_lo, sqrt12_hi, hb.1, hb.2]
  · nlinarith [sqrt12_lo, sqrt12_hi, hb.1, hb.2]

/-- `π`, rounded to eleven decimal places, is Mādhava's `3.14159265359`. -/
theorem sqrt12_pi_round : round (π * 10 ^ 11) = 314159265359 := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> nlinarith [pi_gt_d20, pi_lt_d20]

/-- **Twenty-one terms round the wrong way.** The 21-term sum, rounded to eleven decimal
places, is `3.14159265360`, not `3.14159265359`. -/
theorem sqrt12_round21 : round (sqrt12Sum 21 * 10 ^ 11) = 314159265360 := by
  have h := sqrt12_err21
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> nlinarith [pi_gt_d20, pi_lt_d20, h.1, h.2]

/-- **Twenty-two terms round to Mādhava's value**, `3.14159265359`. -/
theorem sqrt12_round22 : round (sqrt12Sum 22 * 10 ^ 11) = 314159265359 := by
  have h := sqrt12_err22
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> nlinarith [pi_gt_d20, pi_lt_d20, h.1, h.2]

/-! ## The series known as Nīlakaṇṭha's -/

/-- The `k`-th term of the series known as Nīlakaṇṭha's, after the leading `3`, counting from
`k = 0`: `(−1)ᵏ · 4/((2k+2)(2k+3)(2k+4))`, i.e. `4/(2·3·4) − 4/(4·5·6) + ⋯`. -/
noncomputable def nilakanthaTerm (k : ℕ) : ℝ :=
  (-1) ^ k * (4 / ((2 * k + 2) * (2 * k + 3) * (2 * k + 4)))

/-- The partial sums of the series known as Nīlakaṇṭha's, in closed form through the Leibniz
partial sums. -/
theorem nilakantha_partial (n : ℕ) :
    ∑ k ∈ range n, nilakanthaTerm k =
      4 * ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i / (2 * i + 1) - 3 - (-1) ^ n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1)]
    unfold nilakanthaTerm
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem nilakantha_summable : Summable nilakanthaTerm := by
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  refine Summable.of_norm_bounded hs fun k => ?_
  unfold nilakanthaTerm
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- **The series known as Nīlakaṇṭha's.** `π − 3 = 4/(2·3·4) − 4/(4·5·6) + 4/(6·7·8) − ⋯`.
Term by term it is four times the cube series of the *Yuktidīpikā*, ch. II, v. 290
(`Yukti.Madhava.series_cube`), `π/4 = 3/4 + 1/(3³−3) − 1/(5³−5) + ⋯`. -/
theorem nilakantha_hasSum : HasSum nilakanthaTerm (π - 3) := by
  have hlim : Tendsto (fun n => ∑ k ∈ range n, nilakanthaTerm k) atTop (𝓝 (π - 3)) := by
    simp_rw [nilakantha_partial]
    have hL : Tendsto (fun n => ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i / (2 * i + 1)) atTop
        (𝓝 (π / 4)) := (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_sum_pi_div_four
    have hz : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have := ((hL.const_mul 4).sub_const 3).sub hz
    convert this using 2
    ring
  have hs := nilakantha_summable
  rw [tendsto_nhds_unique hlim hs.hasSum.tendsto_sum_nat] at *
  exact hs.hasSum

/-- **The series known as Nīlakaṇṭha's**, with the leading `3`, in its usual modern form:
`π = 3 + 4/(2·3·4) − 4/(4·5·6) + 4/(6·7·8) − ⋯`. The *Yuktidīpikā*, ch. II, v. 290, divides
four times the diameter by `3³ − 3`, `5³ − 5`, … instead, which gives the same terms
(`nilakantha_hasSum`). -/
theorem nilakantha : π = 3 + ∑' k, nilakanthaTerm k := by
  rw [nilakantha_hasSum.tsum_eq]; ring

end Yukti.Madhava
