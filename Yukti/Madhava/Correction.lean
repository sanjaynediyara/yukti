import Mathlib

/-!
# Mādhava's end corrections (*antya-saṃskāra*)

The series `π/4 = 1 − 1/3 + 1/5 − 1/7 + ⋯` converges hopelessly slowly: to get eleven digits
one would need about a hundred billion terms. Mādhava (c. 1340–1425) did not add more terms.
He stopped after `n` terms and added a *correction* `± F(n)` for everything he had left out.
Three successively better corrections are recorded in the Kerala texts:

* `F₁(n) = 1/(4n)`,
* `F₂(n) = n/(4n² + 1)`,
* `F₃(n) = (n² + 1)/(4n³ + 5n)`.

`F₂` and `F₃` are stated in Jyeṣṭhadeva's *Yuktibhāṣā* (Malayalam, c. 1530, chapter 6) and in
the *Yuktidīpikā* commentary on Nīlakaṇṭha's *Tantrasaṅgraha*; `F₁` appears in the
*Yuktibhāṣā* as the first step towards `F₂`. (Sources: the Wikipedia article *Madhava's
correction term* and the 2008 edition of the *Yuktibhāṣā* by Sarma, Ramasubramanian, Srinivas
and Sriram.)

## The *Yuktibhāṣā*'s criterion

The *Yuktibhāṣā* explains how a correction is judged. If you stop after `n` terms, the
correction `F(n)` and the correction `F(n+1)` for one more term must together make up the
term between them: `F(n) + F(n+1) ≈ 1/(2n+1)`. The better this holds, the better the
correction.

This file proves that remark as a theorem. (The resulting two-sided bound is already in the
literature: see Wikipedia, *Madhava's correction term*, citing Sarma et al. 2008, vol. I,
pp. 201–207, and R. Roy 2011.) Write the error left after correcting as
`e(n) = (−1)ⁿ (π/4 − Sₙ) − F(n)`. Then *exactly*

  `e(n) + e(n+1) = δ(n)`,  where  `δ(n) = 1/(2n+1) − F(n) − F(n+1)`

is how far the criterion fails. If `δ` shrinks steadily, the error is trapped between `0` and
`δ(n)` (`Yukti.Madhava.criterion`). So the error is never larger than the defect in the
criterion; for Mādhava's three corrections `Yukti.Madhava.Sthaulya` adds that it is more than
half the defect at `n` and less than half the defect at `n − 1`. For the three corrections the
defects are exact rational functions:

* `δ₁(n) = −1 / (4n(n+1)(2n+1))`, of order `1/n³`,
* `δ₂(n) = 4 / ((2n+1)(4n²+1)(4n²+8n+5))`, of order `1/n⁵`,
* `δ₃(n) = −9 / (n(n+1)(2n+1)(4n²+5)(4n²+8n+9))`, of order `1/n⁷`.

Each extra correction buys two more powers of `n`. With fifty terms and `F₃`, `π` is fixed to
within `1.35 × 10⁻¹²` (`Yukti.Madhava.fifty_terms`).

Finally, a computation that needs no `π` at all: forty terms of the series with the third
correction, scaled to a circle of diameter `9 × 10¹¹` and with the final fraction dropped, give
**exactly** Mādhava's circumference `2 827 433 388 233` (`Yukti.Madhava.forty_terms_floor`).
The value appears in V. N. Krishnachandran's Table 3 (arXiv:2405.11144, 2024), in the column
headed "final rounding"; here it is checked exactly. That column in fact lists the integer parts
(at forty terms the exact value is `…233.89`, at forty-two `…232.999`, and it gives `…233` and
`…232`), so "fraction dropped" here is what his column computes, not a different rule. It is one
cell of a search, not an explanation: as terms are added the value passes through `…233`, and
with the fraction rounded to the nearest unit it is forty-two terms that give it
(`Yukti.Madhava.forty_two_terms_round`).
-/

open Real Finset Filter Topology

namespace Yukti.Madhava

/-! ## The series, the corrections, and the defects -/

/-- The first `n` terms of Mādhava's series: `Sₙ = 1 − 1/3 + 1/5 − ⋯ ± 1/(2n−1)`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k / (2 * k + 1)

/-- Mādhava's first correction, `1/(4n)`. -/
noncomputable def F1 (n : ℕ) : ℝ := 1 / (4 * n)

/-- Mādhava's second correction, `n/(4n² + 1)`. -/
noncomputable def F2 (n : ℕ) : ℝ := n / (4 * n ^ 2 + 1)

/-- Mādhava's third correction, `(n² + 1)/(4n³ + 5n)`. -/
noncomputable def F3 (n : ℕ) : ℝ := (n ^ 2 + 1) / (4 * n ^ 3 + 5 * n)

/-- The defect of the first correction in the criterion. -/
noncomputable def δ1 (n : ℕ) : ℝ := -1 / (4 * n * (n + 1) * (2 * n + 1))

/-- The defect of the second correction in the criterion. -/
noncomputable def δ2 (n : ℕ) : ℝ := 4 / ((2 * n + 1) * (4 * n ^ 2 + 1) * (4 * n ^ 2 + 8 * n + 5))

/-- The defect of the third correction in the criterion. -/
noncomputable def δ3 (n : ℕ) : ℝ :=
  -9 / (n * (n + 1) * (2 * n + 1) * (4 * n ^ 2 + 5) * (4 * n ^ 2 + 8 * n + 9))

/-- The error left after stopping at `n` terms and adding the correction `F`, with the sign
`(−1)ⁿ` taken out: `π/4 = Sₙ + (−1)ⁿ (F(n) + err F n)`. -/
noncomputable def err (F : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ n * (π / 4 - S n) - F n

/-! ## The criterion, as a theorem -/

/-- **The *Yuktibhāṣā*'s criterion.** Suppose an error sequence `e` tends to `0` and consecutive
errors add up to a defect `δ` that never increases: `e n + e (n+1) = δ n`. Then each error is
trapped: `δ n − δ (n+1) ≤ e n ≤ δ n`. In words: if a correction nearly satisfies
"`F(n) + F(n+1)` equals the term between them", it is wrong by at most the amount it fails by. -/
theorem criterion {e δ : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n, 1 ≤ n → e n + e (n + 1) = δ n)
    (hδ : ∀ n, 1 ≤ n → δ (n + 1) ≤ δ n) (n : ℕ) (hn : 1 ≤ n) :
    δ n - δ (n + 1) ≤ e n ∧ e n ≤ δ n := by
  -- every error from index 1 on is nonnegative
  have hpos : ∀ m, 1 ≤ m → 0 ≤ e m := by
    intro m hm
    have hanti : Antitone (fun j : ℕ => e (m + 2 * j)) := by
      refine antitone_nat_of_succ_le fun j => ?_
      have h1 := hrec (m + 2 * j) (by omega)
      have h2 := hrec (m + 2 * j + 1) (by omega)
      have h3 := hδ (m + 2 * j) (by omega)
      have : m + 2 * (j + 1) = m + 2 * j + 1 + 1 := by ring
      simp only [this]
      linarith
    have hlim : Tendsto (fun j : ℕ => e (m + 2 * j)) atTop (𝓝 0) :=
      he.comp (tendsto_atTop_mono (fun j => show j ≤ m + 2 * j by omega) tendsto_id)
    simpa using hanti.le_of_tendsto hlim 0
  have h0 := hpos n hn
  have h1 := hpos (n + 1) (by omega)
  have h2 := hpos (n + 2) (by omega)
  have hr := hrec n hn
  have hr1 := hrec (n + 1) (by omega)
  constructor <;> linarith

/-- The mirror image of `criterion`, for a defect that never decreases (and so is `≤ 0`):
`δ n ≤ e n ≤ δ n − δ (n+1)`. -/
theorem criterion' {e δ : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n, 1 ≤ n → e n + e (n + 1) = δ n)
    (hδ : ∀ n, 1 ≤ n → δ n ≤ δ (n + 1)) (n : ℕ) (hn : 1 ≤ n) :
    δ n ≤ e n ∧ e n ≤ δ n - δ (n + 1) := by
  have := criterion (e := fun m => -e m) (δ := fun m => -δ m) (by simpa using he.neg)
    (fun m hm => show -e m + -e (m + 1) = -δ m by linarith [hrec m hm])
    (fun m hm => show -δ (m + 1) ≤ -δ m by linarith [hδ m hm]) n hn
  constructor <;> linarith [this.1, this.2]

/-! ## The error of a corrected sum -/

/-- The error identity behind the criterion: for any correction `F`,
`err F n + err F (n+1) = 1/(2n+1) − F n − F (n+1)`. This is exact; nothing is approximated. -/
theorem err_add (F : ℕ → ℝ) (n : ℕ) :
    err F n + err F (n + 1) = 1 / (2 * n + 1) - F n - F (n + 1) := by
  unfold err S
  rw [sum_range_succ, pow_succ]
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have key : (-1 : ℝ) ^ n * (-1) ^ n / (2 * n + 1) = 1 / (2 * n + 1) := by rw [hsq]
  linear_combination key

/-- If the correction tends to `0`, so does the corrected error. -/
theorem err_tendsto {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0)) :
    Tendsto (err F) atTop (𝓝 0) := by
  have hS : Tendsto (fun n => π / 4 - S n) atTop (𝓝 0) := by
    have := (Real.tendsto_sum_pi_div_four).const_sub (π / 4)
    simpa [S] using this
  have hsign : Tendsto (fun n => (-1 : ℝ) ^ n * (π / 4 - S n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun n => ‖(-1 : ℝ) ^ n * (π / 4 - S n)‖) = fun n => ‖π / 4 - S n‖ := by
      funext n; simp [norm_mul]
    rw [this]
    exact (tendsto_zero_iff_norm_tendsto_zero).1 hS
  have := hsign.sub hF
  rw [sub_zero] at this
  exact this

/-- A nonnegative correction bounded by `1/n` (for `n ≥ 1`) tends to zero. -/
theorem tendsto_of_le_inv {F : ℕ → ℝ} (h0 : ∀ n, 1 ≤ n → 0 ≤ F n)
    (h1 : ∀ n, 1 ≤ n → F n ≤ 1 / n) : Tendsto F atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop 1] with n hn using h0 n hn
  · filter_upwards [eventually_ge_atTop 1] with n hn using h1 n hn

/-- Turning a two-sided bound into a bound on size: if `δ n ≤ e n ≤ δ n − δ (n+1)` and
`δ n ≤ δ (n+1)`, then `|e n| ≤ |δ n|`. -/
theorem abs_le_of_neg {e δ : ℝ} {δ' : ℝ} (h : δ ≤ e ∧ e ≤ δ - δ') (hδ' : δ ≤ δ') :
    |e| ≤ |δ| := by
  rw [abs_le]; constructor <;> [skip; skip] <;> cases abs_cases δ <;> linarith [h.1, h.2]

/-- If `δ n − δ (n+1) ≤ e n ≤ δ n` and `δ (n+1) ≤ δ n`, then `|e n| ≤ |δ n|`. -/
theorem abs_le_of_pos {e δ : ℝ} {δ' : ℝ} (h : δ - δ' ≤ e ∧ e ≤ δ) (hδ' : δ' ≤ δ) :
    |e| ≤ |δ| := by
  rw [abs_le]; constructor <;> cases abs_cases δ <;> linarith [h.1, h.2]

/-- The corrected sum misses `π/4` by exactly `± err`:
`π/4 − (Sₙ + (−1)ⁿ F(n)) = (−1)ⁿ · err F n`. -/
theorem pi_div_four_sub (F : ℕ → ℝ) (n : ℕ) :
    π / 4 - (S n + (-1) ^ n * F n) = (-1) ^ n * err F n := by
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  unfold err
  linear_combination (S n - π / 4) * hsq

/-! ## The three corrections -/

section corrections

variable {n : ℕ}

private lemma cast_pos' (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

/-- The defect of `F₁`: `1/(2n+1) − F₁(n) − F₁(n+1) = δ₁(n)`. -/
theorem defect1 (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) + 1) - F1 n - F1 (n + 1) = δ1 n := by
  have := cast_pos' hn
  unfold F1 δ1; push_cast
  field_simp; ring

/-- The defect of `F₂`: `1/(2n+1) − F₂(n) − F₂(n+1) = δ₂(n)`. -/
theorem defect2 (n : ℕ) : 1 / (2 * (n : ℝ) + 1) - F2 n - F2 (n + 1) = δ2 n := by
  unfold F2 δ2; push_cast
  field_simp; ring

/-- The defect of `F₃`: `1/(2n+1) − F₃(n) − F₃(n+1) = δ₃(n)`. -/
theorem defect3 (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) + 1) - F3 n - F3 (n + 1) = δ3 n := by
  have := cast_pos' hn
  have h1 : (4 * (n : ℝ) ^ 3 + 5 * n) ≠ 0 := by positivity
  have h2 : (4 * ((n : ℝ) + 1) ^ 3 + 5 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  unfold F3 δ3; push_cast
  field_simp; ring

theorem δ1_mono (hn : 1 ≤ n) : δ1 n ≤ δ1 (n + 1) := by
  have := cast_pos' hn
  unfold δ1; push_cast
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr <;> linarith

theorem δ2_anti (n : ℕ) : δ2 (n + 1) ≤ δ2 n := by
  unfold δ2; push_cast
  gcongr <;> linarith

theorem δ3_mono (hn : 1 ≤ n) : δ3 n ≤ δ3 (n + 1) := by
  have := cast_pos' hn
  unfold δ3; push_cast
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr <;> linarith

theorem δ1_nonpos (n : ℕ) : δ1 n ≤ 0 := by
  unfold δ1; apply div_nonpos_of_nonpos_of_nonneg (by norm_num); positivity

theorem δ2_nonneg (n : ℕ) : 0 ≤ δ2 n := by unfold δ2; positivity

theorem δ3_nonpos (n : ℕ) : δ3 n ≤ 0 := by
  unfold δ3; apply div_nonpos_of_nonpos_of_nonneg (by norm_num); positivity

theorem F1_tendsto : Tendsto F1 atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => by unfold F1; positivity) (fun n hn => ?_)
  have := cast_pos' hn
  unfold F1
  apply one_div_le_one_div_of_le this; linarith

theorem F2_tendsto : Tendsto F2 atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => by unfold F2; positivity) (fun n hn => ?_)
  have := cast_pos' hn
  unfold F2
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith

theorem F3_tendsto : Tendsto F3 atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => by unfold F3; positivity) (fun n hn => ?_)
  have := cast_pos' hn
  unfold F3
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith [sq_nonneg (n : ℝ), pow_pos this 3]

/-- **First correction.** Stopping after `n` terms and adding `±1/(4n)` overshoots: the error
is negative, trapped between `δ₁(n) ≈ −1/(8n³)` and `δ₁(n) − δ₁(n+1) ≈ −3/(8n⁴)`. For `n ≥ 2`
the error itself lies between half of `δ₁(n)` and half of `δ₁(n−1)` (`half_bounds_F1`). -/
theorem correction1 (hn : 1 ≤ n) : δ1 n ≤ err F1 n ∧ err F1 n ≤ δ1 n - δ1 (n + 1) :=
  criterion' (e := err F1) (δ := δ1) (err_tendsto F1_tendsto)
    (fun m hm => by rw [err_add]; exact defect1 hm) (fun m hm => δ1_mono hm) n hn

/-- **Second correction.** With `±n/(4n²+1)` the error is trapped between
`δ₂(n) − δ₂(n+1) ≈ 5/(8n⁶)` and `δ₂(n) ≈ 1/(8n⁵)`. For `n ≥ 2` the error itself lies
between half of `δ₂(n)` and half of `δ₂(n−1)` (`half_bounds_F2`). -/
theorem correction2 (hn : 1 ≤ n) : δ2 n - δ2 (n + 1) ≤ err F2 n ∧ err F2 n ≤ δ2 n :=
  criterion (e := err F2) (δ := δ2) (err_tendsto F2_tendsto)
    (fun m _ => by rw [err_add]; exact defect2 m) (fun m _ => δ2_anti m) n hn

/-- **Third correction.** With `±(n²+1)/(4n³+5n)` the error is trapped between
`δ₃(n) ≈ −9/(32n⁷)` and `δ₃(n) − δ₃(n+1) ≈ −63/(32n⁸)`. For `n ≥ 2` the error itself lies
between half of `δ₃(n)` and half of `δ₃(n−1)` (`half_bounds_F3`). -/
theorem correction3 (hn : 1 ≤ n) : δ3 n ≤ err F3 n ∧ err F3 n ≤ δ3 n - δ3 (n + 1) :=
  criterion' (e := err F3) (δ := δ3) (err_tendsto F3_tendsto)
    (fun m hm => by rw [err_add]; exact defect3 hm) (fun m hm => δ3_mono hm) n hn

/-- **Mādhava's first correction, as a bound on `π`.** For every `n ≥ 1`,
`|π/4 − (1 − 1/3 + ⋯ ± 1/(2n−1) ∓ 1/(4n))| ≤ 1/(4n(n+1)(2n+1))`. -/
theorem madhava_F1 (hn : 1 ≤ n) : |π / 4 - (S n + (-1) ^ n * F1 n)| ≤ |δ1 n| := by
  rw [pi_div_four_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_le_of_neg (correction1 hn) (δ1_mono hn)

/-- **Mādhava's second correction, as a bound on `π`.** For every `n ≥ 1`,
`|π/4 − (Sₙ ± n/(4n²+1))| ≤ 4/((2n+1)(4n²+1)(4n²+8n+5))`. -/
theorem madhava_F2 (hn : 1 ≤ n) : |π / 4 - (S n + (-1) ^ n * F2 n)| ≤ |δ2 n| := by
  rw [pi_div_four_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_le_of_pos (correction2 hn) (δ2_anti n)

/-- **Mādhava's third correction, as a bound on `π`.** For every `n ≥ 1`,
`|π/4 − (Sₙ ± (n²+1)/(4n³+5n))| ≤ 9/(n(n+1)(2n+1)(4n²+5)(4n²+8n+9))`. -/
theorem madhava_F3 (hn : 1 ≤ n) : |π / 4 - (S n + (-1) ^ n * F3 n)| ≤ |δ3 n| := by
  rw [pi_div_four_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_le_of_neg (correction3 hn) (δ3_mono hn)

end corrections

/-! ## Numbers -/

/-- **Fifty terms and the third correction fix `π` to within `1.35 × 10⁻¹²`.**
(For comparison, and not part of this statement: fifty terms without the correction give
`3.1216…`, wrong already in the second decimal place.) -/
theorem fifty_terms : |π - 4 * (S 50 + F3 50)| < 135 / 10 ^ 14 := by
  have h := madhava_F3 (n := 50) (by norm_num)
  have hs : ((-1 : ℝ) ^ 50) = 1 := by norm_num
  rw [hs, one_mul] at h
  have h4 : |π - 4 * (S 50 + F3 50)| = 4 * |π / 4 - (S 50 + F3 50)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 1; ring
  rw [h4]
  have hδ : |δ3 50| < 135 / 10 ^ 14 / 4 := by
    unfold δ3; norm_num [abs_div]
  linarith

/-! ## A reconstruction of Mādhava's own number, in exact rational arithmetic -/

/-- The partial sums over `ℚ`. -/
def SQ (n : ℕ) : ℚ := ∑ k ∈ range n, (-1 : ℚ) ^ k / (2 * k + 1)

/-- The third correction over `ℚ`. -/
def F3Q (n : ℕ) : ℚ := (n ^ 2 + 1) / (4 * n ^ 3 + 5 * n)

/-- The circumference that forty terms and the third correction give for a circle of diameter
`9 × 10¹¹` (Mādhava's *nava-nikharva*). -/
def circumference40 : ℚ := 9 * 10 ^ 11 * (4 * (SQ 40 + F3Q 40))

theorem SQ_cast (n : ℕ) : ((SQ n : ℚ) : ℝ) = S n := by
  unfold SQ S; push_cast; rfl

theorem F3Q_cast (n : ℕ) : ((F3Q n : ℚ) : ℝ) = F3 n := by
  unfold F3Q F3; push_cast; rfl

/-- **Forty terms, fraction dropped, give Mādhava's number.** Forty terms of the series with the
third correction, for a circle of diameter `9 × 10¹¹`, give `2 827 433 388 233.88…`; dropping the
fraction gives the circumference in Mādhava's verse, `2 827 433 388 233`. This is not evidence of
how he computed it: as the number of terms grows the value passes through …233 on its way down,
and some term count hits it under each way of handling fractions. The value appears in
V. N. Krishnachandran, arXiv:2405.11144 (2024), Table 3, in the column headed "final rounding",
whose entries are in fact the integer parts (this one, and `…232` for the `…232.999` of forty-two
terms); he concludes that the series does not explain Mādhava's number and that its origin
remains open. -/
theorem forty_terms_floor : ⌊circumference40⌋ = 2827433388233 := by
  rw [Int.floor_eq_iff]
  norm_num [circumference40, SQ, F3Q, Finset.sum_range_succ]

/-- Rounding the same number to the nearest unit instead gives `…234`, one too many. With
rounding it is forty-two terms that give `…233` (`forty_two_terms_round`), so the match fixes
neither the number of terms nor the handling of the fraction. -/
theorem forty_terms_round : round circumference40 = 2827433388234 := by
  rw [round_eq, Int.floor_eq_iff]
  norm_num [circumference40, SQ, F3Q, Finset.sum_range_succ]

/-- Forty-two terms with the third correction, for the same diameter, give
`2 827 433 388 232.999…`, which rounds to the circumference in Mādhava's verse,
`2 827 433 388 233`. -/
theorem forty_two_terms_round :
    round ((9 : ℚ) * 10 ^ 11 * (4 * (SQ 42 + F3Q 42))) = 2827433388233 := by
  rw [round_eq, Int.floor_eq_iff]
  norm_num [SQ, F3Q, Finset.sum_range_succ]

end Yukti.Madhava
