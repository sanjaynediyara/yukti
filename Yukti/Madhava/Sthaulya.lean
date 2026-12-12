import Yukti.Madhava.Correction

/-!
# The *sthaulya*: how wrong a correction is, and what it buys

This file follows V. N. Krishnachandran, *On Mādhava and his correction terms for the
Mādhava–Leibniz series for π*, arXiv:2405.11134 (2024), §§5–8.

## Notation

Krishnachandran writes the series as stopping at the odd number `p = 2n − 1` and the
correction as `f(p) = F(n)`. The Kerala texts measure the inaccuracy of a correction by its
*sthaulya* ("grossness"); in his notation (§5) it is

  `I(p) = f(p − 2) + f(p) − 1/p`,

which at `p = 2n + 1` is `F(n) + F(n+1) − 1/(2n+1)`: exactly the defect `δ(n)` of
`Yukti.Madhava.criterion` with the sign changed (`sthaulya_eq_neg`). So everything proved here
is about the same quantity as `Yukti.Madhava.Correction`, read in his terms.

## What is proved

1. **Half-sthaulya bounds (his §7.1).** For each of Mādhava's three corrections, the error of
   the corrected sum is more than half the sthaulya at `n` and less than half the sthaulya at
   `n − 1`: `½|δ(n)| < |π/4 − (Sₙ ± F(n))|` and `|π/4 − (Sₙ₊₁ ∓ F(n+1))| < ½|δ(n)|`. These
   bounds complement those of `Yukti.Madhava.Correction` rather than replace them. With `n`
   terms the new upper bound is `½|δ(n−1)|`, against `|δ(n)|` in `Yukti.Madhava.madhava_F3`
   and its siblings: it is the smaller one from `n = 5, 8, 11` on for `F₁, F₂, F₃`, and nears
   half of `|δ(n)|` only as `n` grows. The new lower bound `½|δ(n)|` beats `|δ(n)| − |δ(n+1)|`
   from `n = 4, 7, 10` on. For fewer terms the older bounds are tighter. Both comparisons come
   down to `½|δ(n)| < |δ(n+1)|`, which is proved to hold exactly from `n = 4, 7, 10` on
   (`half_bound_crossover_F1`, `_F2`, `_F3`). The proof of the bounds needs the defects to be
   strictly *convex* (or concave), which is proved below for Mādhava's three corrections.
2. **Continued fraction (his §7.2).** Mādhava's corrections are the first three convergents of
   `1/(x + 2²/(x + 4²/(x + 6²/(x + ⋯))))` at `x = 4n` (`F1_eq_K`, `F2_eq_K`, `F3_eq_K`).
3. **Fourth and fifth corrections (his §7.3).** The next two convergents, `F₄` and `F₅`, are
   **Krishnachandran's own extension**, not Mādhava's. Their defects are exact rational
   functions of order `1/n⁹` and `1/n¹¹`, they agree with his closed forms `f₄, f₅, I₄, I₅`
   in `p`, and with twenty terms the fifth correction fixes π to within `1.02 × 10⁻¹³`.
4. **Series for π (his §8).** Every correction with `F(n) → 0` gives a series for π: the
   corrected partial sums telescope into `π/4 = (1 − F(1)) + Σ (−1)ᵏ (1/(2k+1) − F(k) − F(k+1))`
   (`tendsto_corrected`). Its terms are the defects with alternating signs, so the series is
   fast when the defect is small. The cases recorded in Kerala texts, per his §8:
   * `π/4 = 3/4 + 1/(3³−3) − 1/(5³−5) + ⋯` (from `F₁`; *Yuktidīpikā* on the
     *Tantrasaṅgraha*, ch. II, v. 290), `series_cube`;
   * `π/4 = 4/(1⁵+4·1) − 4/(3⁵+4·3) + 4/(5⁵+4·5) − ⋯` (from `F₂`; vv. 287–288: "The fifth
     powers of 1, etc., plus four times the number…"), `series_fifth_power`;
   * `π/4 = 1/2 + 1/(2²−1) − 1/(4²−1) + 1/(6²−1) − ⋯` (from the non-optimal correction
     `1/(4n−2)`; v. 292), `series_verse_292`;
   * `π/8 = 1/(2²−1) + 1/(6²−1) + 1/(10²−1) + ⋯` and `π/8 = 1/2 − 1/(4²−1) − 1/(8²−1) − ⋯`,
     quoted in the *Yuktibhāṣā*; the verses also stand in the *Yuktidīpikā*, ch. II,
     vv. 293–294 (`series_pi_div_eight_odd`, `series_pi_div_eight_even`). These two are no
     faster than the original series: their partial sums are half those of
     `1 − 1/3 + 1/5 − ⋯` with its terms taken in pairs (`S_pairs`, `S_pairs'`).
   The series from `F₃` (`series_third`) is his eq. (43); he notes that this case is not
   discussed in the Kerala texts, and cites M. D. Srinivas (NPTEL lecture 31) for an equivalent
   form.

Convergence of `1 − 1/3 + 1/5 − ⋯` itself is taken from Mathlib (`Real.tendsto_sum_pi_div_four`),
as in `Yukti.Madhava.Correction`; `Yukti.Yuktibhasa.madhava_leibniz_jyesthadeva` proves the same
fact by Jyeṣṭhadeva's route.
-/

open Real Finset Filter Topology

namespace Yukti.Madhava

/-! ## The sthaulya -/

/-- The *sthaulya* of a correction `F` at `p = 2n+1`, the Kerala texts' measure of its
inaccuracy, in Krishnachandran's notation: `I(2n+1) = F(n) + F(n+1) − 1/(2n+1)`. -/
noncomputable def sthaulya (F : ℕ → ℝ) (n : ℕ) : ℝ := F n + F (n + 1) - 1 / (2 * (n : ℝ) + 1)

/-- The sthaulya is the defect in the *Yuktibhāṣā*'s criterion (`criterion`) with the sign
changed: the errors `err F n` and `err F (n+1)`, each with its alternating sign taken out, add up
to minus the sthaulya. -/
theorem sthaulya_eq_neg (F : ℕ → ℝ) (n : ℕ) : err F n + err F (n + 1) = -sthaulya F n := by
  rw [err_add, sthaulya]; ring

/-! ## 1. Half-sthaulya bounds -/

/-- **The half-defect criterion.** If the errors tend to `0`, add up in pairs to a defect `δ`,
and the steps `δ n − δ (n+1)` strictly shrink (the defect is strictly convex), then each error
is strictly more than half the defect, and the next one strictly less than half of it. -/
theorem half_criterion {e δ : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n, 1 ≤ n → e n + e (n + 1) = δ n)
    (hconv : ∀ n, 1 ≤ n → δ (n + 1) - δ (n + 1 + 1) < δ n - δ (n + 1)) (n : ℕ) (hn : 1 ≤ n) :
    δ n / 2 < e n ∧ e (n + 1) < δ n / 2 := by
  set g : ℕ → ℝ := fun m => e m - δ m / 2 with hg
  have hgt : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (e m - e (m + 1)) / 2) atTop (𝓝 0) := by
      have := (he.sub (he.comp (tendsto_add_atTop_nat 1))).div_const 2
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [hg]
    have := hrec m hm
    linarith
  have hgrec : ∀ m, 1 ≤ m → g m + g (m + 1) = (δ m - δ (m + 1)) / 2 := by
    intro m hm
    simp only [hg]
    have := hrec m hm
    linarith
  have hc := criterion (e := g) (δ := fun m => (δ m - δ (m + 1)) / 2) hgt hgrec
    (fun m hm => by
      have := hconv m hm
      change (δ (m + 1) - δ (m + 1 + 1)) / 2 ≤ (δ m - δ (m + 1)) / 2
      linarith) n hn
  have hs := hconv n hn
  have h1 := hc.1
  simp only [hg] at h1
  have hr := hrec n hn
  constructor <;> linarith

/-- The mirror image of `half_criterion`, for a strictly concave defect. -/
theorem half_criterion' {e δ : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n, 1 ≤ n → e n + e (n + 1) = δ n)
    (hconv : ∀ n, 1 ≤ n → δ n - δ (n + 1) < δ (n + 1) - δ (n + 1 + 1)) (n : ℕ) (hn : 1 ≤ n) :
    e n < δ n / 2 ∧ δ n / 2 < e (n + 1) := by
  have := half_criterion (e := fun m => -e m) (δ := fun m => -δ m) (by simpa using he.neg)
    (fun m hm => show -e m + -e (m + 1) = -δ m by linarith [hrec m hm])
    (fun m hm => show -δ (m + 1) - -δ (m + 1 + 1) < -δ m - -δ (m + 1) by
      linarith [hconv m hm]) n hn
  constructor <;> linarith [this.1, this.2]

/-- The corrected sum misses `π/4` by exactly `|err F n|`. -/
theorem abs_corrected (F : ℕ → ℝ) (n : ℕ) :
    |π / 4 - (S n + (-1) ^ n * F n)| = |err F n| := by
  rw [pi_div_four_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Half-sthaulya bounds for a correction whose defect is negative, increasing and strictly
concave (used below for `F₁` and `F₃`). -/
theorem half_bounds_neg {F δ : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (hdef : ∀ n : ℕ, 1 ≤ n → 1 / (2 * (n : ℝ) + 1) - F n - F (n + 1) = δ n)
    (hmono : ∀ n, 1 ≤ n → δ n ≤ δ (n + 1))
    (hconv : ∀ n, 1 ≤ n → δ n - δ (n + 1) < δ (n + 1) - δ (n + 1 + 1)) (n : ℕ) (hn : 1 ≤ n) :
    |δ n| / 2 < |π / 4 - (S n + (-1) ^ n * F n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F (n + 1))| < |δ n| / 2 := by
  have he := err_tendsto hF
  have hrec : ∀ m, 1 ≤ m → err F m + err F (m + 1) = δ m := fun m hm => by
    rw [err_add]; exact hdef m hm
  have hneg : ∀ m, 1 ≤ m → err F m ≤ 0 := fun m hm => by
    have := (criterion' he hrec hmono m hm).2
    linarith [hmono m hm]
  have hδ : δ n ≤ 0 := by
    have := hrec n hn
    linarith [hneg n hn, hneg (n + 1) (by omega)]
  have hb := half_criterion' he hrec hconv n hn
  rw [abs_corrected, abs_corrected, abs_of_nonpos (hneg n hn),
    abs_of_nonpos (hneg (n + 1) (by omega)), abs_of_nonpos hδ]
  constructor <;> linarith [hb.1, hb.2]

/-- Half-sthaulya bounds for a correction whose defect is positive, decreasing and strictly
convex (used below for `F₂`). -/
theorem half_bounds_pos {F δ : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (hdef : ∀ n : ℕ, 1 ≤ n → 1 / (2 * (n : ℝ) + 1) - F n - F (n + 1) = δ n)
    (hanti : ∀ n, 1 ≤ n → δ (n + 1) ≤ δ n)
    (hconv : ∀ n, 1 ≤ n → δ (n + 1) - δ (n + 1 + 1) < δ n - δ (n + 1)) (n : ℕ) (hn : 1 ≤ n) :
    |δ n| / 2 < |π / 4 - (S n + (-1) ^ n * F n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F (n + 1))| < |δ n| / 2 := by
  have he := err_tendsto hF
  have hrec : ∀ m, 1 ≤ m → err F m + err F (m + 1) = δ m := fun m hm => by
    rw [err_add]; exact hdef m hm
  have hpos : ∀ m, 1 ≤ m → 0 ≤ err F m := fun m hm => by
    have := (criterion he hrec hanti m hm).1
    linarith [hanti m hm]
  have hδ : 0 ≤ δ n := by
    have := hrec n hn
    linarith [hpos n hn, hpos (n + 1) (by omega)]
  have hb := half_criterion he hrec hconv n hn
  rw [abs_corrected, abs_corrected, abs_of_nonneg (hpos n hn),
    abs_of_nonneg (hpos (n + 1) (by omega)), abs_of_nonneg hδ]
  constructor <;> linarith [hb.1, hb.2]

/-! ### Convexity of the defects

Each first difference `δ(n) − δ(n+1)` is a constant over a product of polynomials with
positive coefficients, so its size strictly shrinks: the defects are strictly convex (or
concave). -/

section convexity

variable {n : ℕ}

private lemma npos (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

theorem δ1_diff (hn : 1 ≤ n) :
    δ1 n - δ1 (n + 1) = -3 / (2 * (n : ℝ) * (n + 2) * (2 * n + 1) * (2 * n + 3)) := by
  have := npos hn
  unfold δ1; push_cast; field_simp; ring

theorem δ1_conv (hn : 1 ≤ n) : δ1 n - δ1 (n + 1) < δ1 (n + 1) - δ1 (n + 1 + 1) := by
  have := npos hn
  rw [δ1_diff hn, δ1_diff (by omega)]; push_cast
  rw [neg_div, neg_div, neg_lt_neg_iff]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  rw [← sub_pos]; ring_nf; positivity

theorem δ2_diff (n : ℕ) :
    δ2 n - δ2 (n + 1) =
      40 / ((2 * (n : ℝ) + 1) * (2 * n + 3) * (4 * n ^ 2 + 1) * (4 * n ^ 2 + 16 * n + 17)) := by
  unfold δ2; push_cast; field_simp; ring

theorem δ2_conv (n : ℕ) : δ2 (n + 1) - δ2 (n + 1 + 1) < δ2 n - δ2 (n + 1) := by
  rw [δ2_diff, δ2_diff]; push_cast
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  rw [← sub_pos]; ring_nf; positivity

theorem δ3_diff (hn : 1 ≤ n) :
    δ3 n - δ3 (n + 1) = -126 / ((n : ℝ) * (n + 2) * (2 * n + 1) * (2 * n + 3) *
      (4 * n ^ 2 + 5) * (4 * n ^ 2 + 16 * n + 21)) := by
  have := npos hn
  unfold δ3; push_cast; field_simp; ring

theorem δ3_conv (hn : 1 ≤ n) : δ3 n - δ3 (n + 1) < δ3 (n + 1) - δ3 (n + 1 + 1) := by
  have := npos hn
  rw [δ3_diff hn, δ3_diff (by omega)]; push_cast
  rw [neg_div, neg_div, neg_lt_neg_iff]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  rw [← sub_pos]; ring_nf; positivity

end convexity

/-- **Half-sthaulya bounds for Mādhava's first correction** (Krishnachandran §7.1). The
corrected sum `Sₙ ± 1/(4n)` misses `π/4` by more than half of `|δ₁(n)|`, and the next one,
`Sₙ₊₁ ∓ 1/(4(n+1))`, by less than half of it. -/
theorem half_bounds_F1 {n : ℕ} (hn : 1 ≤ n) :
    |δ1 n| / 2 < |π / 4 - (S n + (-1) ^ n * F1 n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F1 (n + 1))| < |δ1 n| / 2 :=
  half_bounds_neg F1_tendsto (fun _ hm => defect1 hm) (fun _ hm => δ1_mono hm)
    (fun _ hm => δ1_conv hm) n hn

/-- **Half-sthaulya bounds for Mādhava's second correction.** -/
theorem half_bounds_F2 {n : ℕ} (hn : 1 ≤ n) :
    |δ2 n| / 2 < |π / 4 - (S n + (-1) ^ n * F2 n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F2 (n + 1))| < |δ2 n| / 2 :=
  half_bounds_pos F2_tendsto (fun m _ => defect2 m) (fun m _ => δ2_anti m)
    (fun m _ => δ2_conv m) n hn

/-- **Half-sthaulya bounds for Mādhava's third correction.** With `n` terms and
`(n²+1)/(4n³+5n)`, the error in `π/4` is more than `9/(2n(n+1)(2n+1)(4n²+5)(4n²+8n+9))`; with
one more term it is less than that. -/
theorem half_bounds_F3 {n : ℕ} (hn : 1 ≤ n) :
    |δ3 n| / 2 < |π / 4 - (S n + (-1) ^ n * F3 n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F3 (n + 1))| < |δ3 n| / 2 :=
  half_bounds_neg F3_tendsto (fun _ hm => defect3 hm) (fun _ hm => δ3_mono hm)
    (fun _ hm => δ3_conv hm) n hn

/-! ### When the half-sthaulya bounds are the tighter ones

Both comparisons with the bounds of `Yukti.Madhava.Correction` turn on one inequality,
`½|δ(n)| < |δ(n+1)|`. When it holds, with `n + 1` terms the new upper bound `½|δ(n)|` is below the
older `|δ(n+1)|`, and with `n` terms the new lower bound `½|δ(n)|` is above the older
`|δ(n)| − |δ(n+1)|`. For each correction it holds from some `n` on and fails before. -/

/-- **First correction:** `½|δ₁(n)| < |δ₁(n+1)|` exactly for `n ≥ 4`; for `n = 1, 2, 3` the
reverse holds. So the half-sthaulya upper bound is the tighter from five terms on, the lower
bound from four. -/
theorem half_bound_crossover_F1 :
    (∀ n : ℕ, 4 ≤ n → |δ1 n| / 2 < |δ1 (n + 1)|) ∧
      ∀ n : ℕ, 1 ≤ n → n < 4 → |δ1 (n + 1)| < |δ1 n| / 2 := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · rw [abs_of_nonpos (δ1_nonpos n), abs_of_nonpos (δ1_nonpos (n + 1))]
    unfold δ1; push_cast
    simp only [neg_div, neg_neg]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    push_cast
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [← sub_pos]; ring_nf; positivity
  · interval_cases n <;> norm_num [δ1, abs_div]

/-- **Second correction:** `½|δ₂(n)| < |δ₂(n+1)|` exactly for `n ≥ 7`; for `n = 1, …, 6` the
reverse holds. So the half-sthaulya upper bound is the tighter from eight terms on, the lower
bound from seven. -/
theorem half_bound_crossover_F2 :
    (∀ n : ℕ, 7 ≤ n → |δ2 n| / 2 < |δ2 (n + 1)|) ∧
      ∀ n : ℕ, 1 ≤ n → n < 7 → |δ2 (n + 1)| < |δ2 n| / 2 := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · rw [abs_of_nonneg (δ2_nonneg n), abs_of_nonneg (δ2_nonneg (n + 1))]
    unfold δ2; push_cast
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 7 := ⟨n - 7, by omega⟩
    push_cast
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [← sub_pos]; ring_nf; positivity
  · interval_cases n <;> norm_num [δ2, abs_div]

/-- **Third correction:** `½|δ₃(n)| < |δ₃(n+1)|` exactly for `n ≥ 10`; for `n = 1, …, 9` the
reverse holds. So the half-sthaulya upper bound is the tighter from eleven terms on, the lower
bound from ten. -/
theorem half_bound_crossover_F3 :
    (∀ n : ℕ, 10 ≤ n → |δ3 n| / 2 < |δ3 (n + 1)|) ∧
      ∀ n : ℕ, 1 ≤ n → n < 10 → |δ3 (n + 1)| < |δ3 n| / 2 := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · rw [abs_of_nonpos (δ3_nonpos n), abs_of_nonpos (δ3_nonpos (n + 1))]
    unfold δ3; push_cast
    simp only [neg_div, neg_neg]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 10 := ⟨n - 10, by omega⟩
    push_cast
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [← sub_pos]; ring_nf; positivity
  · interval_cases n <;> norm_num [δ3, abs_div]

/-! ## 2. The corrections as convergents of a continued fraction -/

/-- `cfDen j m x = x + (2j)²/(x + (2j+2)²/(⋯ + ⋯/x))`, with `m` fractions. -/
noncomputable def cfDen : ℕ → ℕ → ℝ → ℝ
  | _, 0, x => x
  | j, m + 1, x => x + (2 * (j : ℝ)) ^ 2 / cfDen (j + 1) m x

/-- The `k`-th convergent of `1/(x + 2²/(x + 4²/(x + 6²/(x + ⋯))))`, for `k ≥ 1` (`K 0` is
`K 1`, by truncated subtraction). -/
noncomputable def K (k : ℕ) (x : ℝ) : ℝ := 1 / cfDen 1 (k - 1) x

/-- Mādhava's first correction is the first convergent: `1/(4n)`. -/
theorem F1_eq_K (n : ℕ) : F1 n = K 1 (4 * n) := by
  simp [F1, K, cfDen]

/-- Mādhava's second correction is the second convergent: `1/(4n + 2²/(4n))`. -/
theorem F2_eq_K {n : ℕ} (hn : 1 ≤ n) : F2 n = K 2 (4 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [F2, K, cfDen]; push_cast
  field_simp; ring

/-- Mādhava's third correction is the third convergent: `1/(4n + 2²/(4n + 4²/(4n)))`. -/
theorem F3_eq_K {n : ℕ} (hn : 1 ≤ n) : F3 n = K 3 (4 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [F3, K, cfDen]; push_cast
  field_simp; ring

/-! ## 3. The fourth and fifth corrections (Krishnachandran's extension) -/

/-- Krishnachandran's fourth correction, the fourth convergent, in Mādhava's variable `n`. -/
noncomputable def F4 (n : ℕ) : ℝ := n * (4 * n ^ 2 + 13) / (16 * n ^ 4 + 56 * n ^ 2 + 9)

/-- Krishnachandran's fifth correction, the fifth convergent. -/
noncomputable def F5 (n : ℕ) : ℝ :=
  (4 * n ^ 4 + 29 * n ^ 2 + 16) / (n * (16 * n ^ 4 + 120 * n ^ 2 + 89))

/-- The defect of `F₄`, of order `1/n⁹`. -/
noncomputable def δ4 (n : ℕ) : ℝ :=
  576 / ((2 * n + 1) * (16 * n ^ 4 + 56 * n ^ 2 + 9) *
    (16 * n ^ 4 + 64 * n ^ 3 + 152 * n ^ 2 + 176 * n + 81))

/-- The defect of `F₅`, of order `1/n¹¹`. -/
noncomputable def δ5 (n : ℕ) : ℝ :=
  -3600 / (n * (n + 1) * (2 * n + 1) * (16 * n ^ 4 + 120 * n ^ 2 + 89) *
    (16 * n ^ 4 + 64 * n ^ 3 + 216 * n ^ 2 + 304 * n + 225))

/-- Krishnachandran's fourth correction `F₄` is the fourth convergent. -/
theorem F4_eq_K {n : ℕ} (hn : 1 ≤ n) : F4 n = K 4 (4 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [F4, K, cfDen]; push_cast
  field_simp; ring

/-- Krishnachandran's fifth correction `F₅` is the fifth convergent. -/
theorem F5_eq_K {n : ℕ} (hn : 1 ≤ n) : F5 n = K 5 (4 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [F5, K, cfDen]; push_cast
  field_simp; ring

/-- Krishnachandran's fourth correction in his variable `p` (the last odd denominator). -/
noncomputable def f4 (p : ℝ) : ℝ :=
  (p ^ 3 + 3 * p ^ 2 + 16 * p + 14) / (2 * p ^ 4 + 8 * p ^ 3 + 40 * p ^ 2 + 64 * p + 48)

/-- Krishnachandran's fifth correction in `p`. -/
noncomputable def f5 (p : ℝ) : ℝ :=
  (p ^ 4 + 4 * p ^ 3 + 35 * p ^ 2 + 62 * p + 94) /
    (2 * p ^ 5 + 10 * p ^ 4 + 80 * p ^ 3 + 200 * p ^ 2 + 368 * p + 240)

/-- Krishnachandran's sthaulya of the fourth correction, `I₄(p)`. -/
noncomputable def I4 (p : ℝ) : ℝ :=
  -576 / (p ^ 9 + 24 * p ^ 7 + 192 * p ^ 5 - 64 * p ^ 3 + 576 * p)

/-- Krishnachandran's sthaulya of the fifth correction, `I₅(p)`. -/
noncomputable def I5 (p : ℝ) : ℝ :=
  14400 / (p ^ 11 + 55 * p ^ 9 + 968 * p ^ 7 + 3520 * p ^ 5 + 9856 * p ^ 3 - 14400 * p)

/-- Krishnachandran's fourth correction (his extension, not Mādhava's) agrees with his own form
of it in the last odd denominator `p`: `F₄(n) = f₄(2n − 1)`. -/
theorem F4_eq_f4 (n : ℕ) : F4 n = f4 (2 * n - 1) := by
  unfold F4 f4
  rw [show (2 * (n : ℝ) - 1) ^ 3 + 3 * (2 * n - 1) ^ 2 + 16 * (2 * n - 1) + 14 =
      2 * (n * (4 * n ^ 2 + 13)) by ring,
    show 2 * (2 * (n : ℝ) - 1) ^ 4 + 8 * (2 * n - 1) ^ 3 + 40 * (2 * n - 1) ^ 2 +
      64 * (2 * n - 1) + 48 = 2 * (16 * n ^ 4 + 56 * n ^ 2 + 9) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Krishnachandran's fifth correction (his extension, not Mādhava's) agrees with his own form
of it in the last odd denominator `p`: `F₅(n) = f₅(2n − 1)`. -/
theorem F5_eq_f5 (n : ℕ) : F5 n = f5 (2 * n - 1) := by
  unfold F5 f5
  rw [show (2 * (n : ℝ) - 1) ^ 4 + 4 * (2 * n - 1) ^ 3 + 35 * (2 * n - 1) ^ 2 +
      62 * (2 * n - 1) + 94 = 4 * (4 * n ^ 4 + 29 * n ^ 2 + 16) by ring,
    show 2 * (2 * (n : ℝ) - 1) ^ 5 + 10 * (2 * n - 1) ^ 4 + 80 * (2 * n - 1) ^ 3 +
      200 * (2 * n - 1) ^ 2 + 368 * (2 * n - 1) + 240 =
      4 * (n * (16 * n ^ 4 + 120 * n ^ 2 + 89)) by ring,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- The defect `δ₄(n)` of the fourth correction is minus Krishnachandran's sthaulya
`I₄(2n + 1)`. -/
theorem δ4_eq_I4 (n : ℕ) : δ4 n = -I4 (2 * n + 1) := by
  unfold δ4 I4
  rw [show (2 * (n : ℝ) + 1) ^ 9 + 24 * (2 * n + 1) ^ 7 + 192 * (2 * n + 1) ^ 5 -
      64 * (2 * n + 1) ^ 3 + 576 * (2 * n + 1) =
      (2 * n + 1) * (16 * n ^ 4 + 56 * n ^ 2 + 9) *
        (16 * n ^ 4 + 64 * n ^ 3 + 152 * n ^ 2 + 176 * n + 81) by ring]
  ring

/-- The defect `δ₅(n)` of the fifth correction is minus Krishnachandran's sthaulya
`I₅(2n + 1)`. -/
theorem δ5_eq_I5 (n : ℕ) : δ5 n = -I5 (2 * n + 1) := by
  unfold δ5 I5
  rw [show (2 * (n : ℝ) + 1) ^ 11 + 55 * (2 * n + 1) ^ 9 + 968 * (2 * n + 1) ^ 7 +
      3520 * (2 * n + 1) ^ 5 + 9856 * (2 * n + 1) ^ 3 - 14400 * (2 * n + 1) =
      4 * (n * (n + 1) * (2 * n + 1) * (16 * n ^ 4 + 120 * n ^ 2 + 89) *
        (16 * n ^ 4 + 64 * n ^ 3 + 216 * n ^ 2 + 304 * n + 225)) by ring]
  rw [show (14400 : ℝ) = 4 * 3600 by norm_num, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  ring

section higher

variable {n : ℕ}

private lemma npos' (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

/-- The defect of `F₄`: `1/(2n+1) − F₄(n) − F₄(n+1) = δ₄(n)`. -/
theorem defect4 (n : ℕ) : 1 / (2 * (n : ℝ) + 1) - F4 n - F4 (n + 1) = δ4 n := by
  unfold F4 δ4; push_cast
  field_simp; ring

/-- The defect of `F₅`: `1/(2n+1) − F₅(n) − F₅(n+1) = δ₅(n)`. -/
theorem defect5 (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) + 1) - F5 n - F5 (n + 1) = δ5 n := by
  have := npos' hn
  unfold F5 δ5; push_cast
  field_simp; ring

theorem δ4_anti (n : ℕ) : δ4 (n + 1) ≤ δ4 n := by
  unfold δ4; push_cast
  gcongr <;> nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem δ5_mono (hn : 1 ≤ n) : δ5 n ≤ δ5 (n + 1) := by
  have := npos' hn
  unfold δ5; push_cast
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr <;> nlinarith

theorem F4_tendsto : Tendsto F4 atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => by unfold F4; positivity) (fun n hn => ?_)
  have := npos' hn
  unfold F4
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith [pow_pos this 2, pow_pos this 4]

theorem F5_tendsto : Tendsto F5 atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => by unfold F5; positivity) (fun n hn => ?_)
  have := npos' hn
  unfold F5
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith [pow_pos this 2, pow_pos this 4, pow_pos this 5]

/-- **Fourth correction (Krishnachandran).** For every `n ≥ 1` the error is at most
`δ₄(n) = 576/((2n+1)(16n⁴+56n²+9)(16n⁴+64n³+152n²+176n+81))`, of order `1/n⁹`. -/
theorem correction_F4 (hn : 1 ≤ n) : |π / 4 - (S n + (-1) ^ n * F4 n)| ≤ |δ4 n| := by
  rw [abs_corrected]
  exact abs_le_of_pos (criterion (e := err F4) (δ := δ4) (err_tendsto F4_tendsto)
    (fun m _ => by rw [err_add]; exact defect4 m) (fun m _ => δ4_anti m) n hn) (δ4_anti n)

/-- **Fifth correction (Krishnachandran).** For every `n ≥ 1` the error is at most `|δ₅(n)|`,
of order `1/n¹¹`. -/
theorem correction_F5 (hn : 1 ≤ n) : |π / 4 - (S n + (-1) ^ n * F5 n)| ≤ |δ5 n| := by
  rw [abs_corrected]
  exact abs_le_of_neg (criterion' (e := err F5) (δ := δ5) (err_tendsto F5_tendsto)
    (fun m hm => by rw [err_add]; exact defect5 hm) (fun m hm => δ5_mono hm) n hn) (δ5_mono hn)

end higher

/-- **Twenty terms and the fifth correction fix π to within `1.02 × 10⁻¹³`.** -/
theorem twenty_terms_F5 : |π - 4 * (S 20 + F5 20)| < 102 / 10 ^ 15 := by
  have h := correction_F5 (n := 20) (by norm_num)
  have hs : ((-1 : ℝ) ^ 20) = 1 := by norm_num
  rw [hs, one_mul] at h
  have h4 : |π - 4 * (S 20 + F5 20)| = 4 * |π / 4 - (S 20 + F5 20)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 1; ring
  rw [h4]
  have hδ : |δ5 20| < 102 / 10 ^ 15 / 4 := by
    unfold δ5; norm_num [abs_div]
  linarith

/-! ## 4. Series for π from the corrections -/

/-- The terms of the series a correction `F` produces: first `1 − F(1)`, then
`(−1)ᵏ (1/(2k+1) − F(k) − F(k+1))`, i.e. `(−1)ᵏ` times the defect at `k`. -/
noncomputable def corrTerm (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - F 1
  | k + 1 => (-1) ^ (k + 1) * (1 / (2 * ((k : ℝ) + 1) + 1) - F (k + 1) - F (k + 2))

/-- The partial sums of the corrected series are the corrected sums: the series telescopes. -/
theorem corrTerm_sum (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), corrTerm F k = S (N + 1) + (-1) ^ (N + 1) * F (N + 1) := by
  induction N with
  | zero => simp [corrTerm, S]; ring
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hS : S (N + 1 + 1) = S (N + 1) + (-1 : ℝ) ^ (N + 1) / (2 * ((N : ℝ) + 1) + 1) := by
      simp only [S]; rw [sum_range_succ]; push_cast; ring
    rw [hS]
    simp only [corrTerm]
    rw [pow_succ (-1 : ℝ) (N + 1)]
    ring

/-- **Every correction gives a series for π.** If `F(n) → 0`, then
`π/4 = (1 − F(1)) + Σₖ (−1)ᵏ (1/(2k+1) − F(k) − F(k+1))`, in the sense that the partial sums
tend to `π/4`. -/
theorem tendsto_corrected {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ range N, corrTerm F k) atTop (𝓝 (π / 4)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [corrTerm_sum]
  have hS : Tendsto (fun N => S (N + 1)) atTop (𝓝 (π / 4)) :=
    (Real.tendsto_sum_pi_div_four).comp (tendsto_add_atTop_nat 1)
  have hF' : Tendsto (fun N => (-1 : ℝ) ^ (N + 1) * F (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul] using
      (tendsto_zero_iff_norm_tendsto_zero.1 (hF.comp (tendsto_add_atTop_nat 1)))
  simpa using hS.add hF'

/-- A series whose `k+1`-st term is at most `1/(k+1)²` in size converges absolutely. -/
theorem summable_of_le_inv_sq {f : ℕ → ℝ} (h : ∀ k, |f (k + 1)| ≤ 1 / ((k : ℝ) + 1) ^ 2) :
    Summable f := by
  have hg : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact (summable_nat_add_iff 1).mp (hg.of_norm_bounded (fun k => by simpa using h k))

/-- From the partial sums and absolute convergence to a `HasSum`. -/
theorem hasSum_corrected {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (hs : Summable (corrTerm F)) : HasSum (corrTerm F) (π / 4) :=
  hs.hasSum_iff_tendsto_nat.mpr (tendsto_corrected hF)

/-- **The cube series** (from `F₁`; *Yuktidīpikā* on the *Tantrasaṅgraha*, ch. II, v. 290):
`π/4 = 3/4 + 1/(3³−3) − 1/(5³−5) + 1/(7³−7) − ⋯`. -/
theorem series_cube :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 3) ^ 3 - (2 * k + 3))) (π / 4 - 3 / 4) := by
  have hterm : ∀ k : ℕ, corrTerm F1 (k + 1) =
      (-1 : ℝ) ^ k / ((2 * k + 3) ^ 3 - (2 * k + 3)) := by
    intro k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [corrTerm, F1]; push_cast
    rw [show (2 * (k : ℝ) + 3) ^ 3 - (2 * k + 3) = 4 * ((k + 1) * (k + 2) * (2 * k + 3)) by ring,
      pow_succ]
    field_simp
    ring
  have hs : Summable (corrTerm F1) := by
    refine summable_of_le_inv_sq (fun k => ?_)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      show (2 * (k : ℝ) + 3) ^ 3 - (2 * k + 3) = 4 * ((k + 1) * (k + 2) * (2 * k + 3)) by ring]
    rw [abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_corrected F1_tendsto hs)
  simp only [hterm] at h
  rwa [show ∑ i ∈ range 1, corrTerm F1 i = 3 / 4 by simp [corrTerm, F1]; norm_num] at h

/-- **The fifth-power series** (from `F₂`; *Yuktidīpikā* on the *Tantrasaṅgraha*, ch. II,
vv. 287–288: "The fifth powers of 1, etc., plus four times the number…"):
`π/4 = 4/(1⁵+4·1) − 4/(3⁵+4·3) + 4/(5⁵+4·5) − ⋯`. -/
theorem series_fifth_power :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (4 / ((2 * k + 1) ^ 5 + 4 * (2 * k + 1)))) (π / 4) := by
  have hterm : ∀ k : ℕ, corrTerm F2 k =
      (-1 : ℝ) ^ k * (4 / ((2 * k + 1) ^ 5 + 4 * (2 * k + 1))) := by
    intro k
    cases k with
    | zero => simp [corrTerm, F2]; norm_num
    | succ k =>
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      simp only [corrTerm, F2]; push_cast
      field_simp
      ring
  have hs : Summable (corrTerm F2) := by
    refine summable_of_le_inv_sq (fun k => ?_)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    push_cast
    rw [abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * (k + 1) + 1) (by norm_num : 2 ≤ 5)]
  have h := hasSum_corrected F2_tendsto hs
  rwa [funext hterm] at h

/-- **The third-correction series** (Krishnachandran's eq. (43); he notes that this case is not
discussed in the Kerala texts):
`π/4 = 7/9 + 36/(2·3·4((3²+4)²+20)) − 36/(4·5·6((5²+4)²+20)) + ⋯`. -/
theorem series_third :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k *
      (36 / ((2 * k + 2) * (2 * k + 3) * (2 * k + 4) * (((2 * k + 3) ^ 2 + 4) ^ 2 + 20))))
      (π / 4 - 7 / 9) := by
  have hterm : ∀ k : ℕ, corrTerm F3 (k + 1) = (-1 : ℝ) ^ k *
      (36 / ((2 * k + 2) * (2 * k + 3) * (2 * k + 4) * (((2 * k + 3) ^ 2 + 4) ^ 2 + 20))) := by
    intro k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [corrTerm, F3]; push_cast
    rw [pow_succ]
    field_simp
    ring
  have hs : Summable (corrTerm F3) := by
    refine summable_of_le_inv_sq (fun k => ?_)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk hk, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5,
      pow_nonneg hk 6]
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_corrected F3_tendsto hs)
  simp only [hterm] at h
  rwa [show ∑ i ∈ range 1, corrTerm F3 i = 7 / 9 by simp [corrTerm, F3]; norm_num] at h

/-- The non-optimal correction `1/(4n − 2)` of verse 292. -/
noncomputable def Fv (n : ℕ) : ℝ := 1 / (4 * n - 2)

theorem Fv_tendsto : Tendsto Fv atTop (𝓝 0) := by
  refine tendsto_of_le_inv (fun n hn => ?_) (fun n hn => ?_)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold Fv; apply div_nonneg (by norm_num); linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold Fv
    apply one_div_le_one_div_of_le (by linarith); linarith

/-- **The verse-292 series** (from the correction `1/(4n−2)`; *Yuktidīpikā* on the
*Tantrasaṅgraha*, ch. II, v. 292): `π/4 = 1/2 + 1/(2²−1) − 1/(4²−1) + 1/(6²−1) − ⋯`. -/
theorem series_verse_292 :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 2) ^ 2 - 1)) (π / 4 - 1 / 2) := by
  have hterm : ∀ k : ℕ, corrTerm Fv (k + 1) = (-1 : ℝ) ^ k / ((2 * k + 2) ^ 2 - 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [corrTerm, Fv]; push_cast
    rw [show 4 * ((k : ℝ) + 1) - 2 = 2 * (2 * k + 1) by ring,
      show 4 * ((k : ℝ) + 2) - 2 = 2 * (2 * k + 3) by ring,
      show (2 * (k : ℝ) + 2) ^ 2 - 1 = (2 * k + 1) * (2 * k + 3) by ring, pow_succ]
    field_simp
    ring
  have hs : Summable (corrTerm Fv) := by
    refine summable_of_le_inv_sq (fun k => ?_)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hterm, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [show (2 * (k : ℝ) + 2) ^ 2 - 1 = (2 * k + 1) * (2 * k + 3) by ring,
      abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_corrected Fv_tendsto hs)
  simp only [hterm] at h
  rwa [show ∑ i ∈ range 1, corrTerm Fv i = 1 / 2 by simp [corrTerm, Fv]; norm_num] at h

/-- One more term of the series. -/
theorem S_succ (n : ℕ) : S (n + 1) = S n + (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
  simp only [S]; rw [sum_range_succ]

/-- Pairing the terms of `1 − 1/3 + 1/5 − ⋯` two at a time from the start. -/
theorem S_pairs (N : ℕ) :
    S (2 * N) = 2 * ∑ k ∈ range N, 1 / ((4 * (k : ℝ) + 2) ^ 2 - 1) := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    have e1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have e2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, e1]; norm_num
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, S_succ, S_succ, ih, e1, e2, sum_range_succ]
    push_cast
    rw [show (4 * (N : ℝ) + 2) ^ 2 - 1 = (4 * N + 1) * (4 * N + 3) by ring]
    field_simp
    ring

/-- Pairing the terms of `1 − 1/3 + 1/5 − ⋯` two at a time after the first. -/
theorem S_pairs' (N : ℕ) :
    S (2 * N + 1) = 1 - 2 * ∑ k ∈ range N, 1 / ((4 * (k : ℝ) + 4) ^ 2 - 1) := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    have e1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have e2 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by rw [pow_succ, e1]; norm_num
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, S_succ, S_succ, ih, e1, e2,
      sum_range_succ]
    push_cast
    rw [show (4 * (N : ℝ) + 4) ^ 2 - 1 = (4 * N + 3) * (4 * N + 5) by ring]
    field_simp
    ring

/-- **`π/8` as a sum of positive terms** (quoted in the *Yuktibhāṣā*; the verses also stand in
the *Yuktidīpikā*, ch. II, vv. 293–294):
`π/8 = 1/(2²−1) + 1/(6²−1) + 1/(10²−1) + ⋯`. -/
theorem series_pi_div_eight_odd :
    HasSum (fun k : ℕ => 1 / ((4 * (k : ℝ) + 2) ^ 2 - 1)) (π / 8) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((4 * (k : ℝ) + 2) ^ 2 - 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    apply div_nonneg (by norm_num); nlinarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have h := (Real.tendsto_sum_pi_div_four).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h2 : Tendsto (fun N : ℕ => S (2 * N) / 2) atTop (𝓝 (π / 4 / 2)) := by
    simpa [S, Function.comp_def] using h.div_const 2
  have : π / 8 = π / 4 / 2 := by ring
  rw [this]
  refine h2.congr (fun N => ?_)
  rw [S_pairs]; ring

/-- **`π/8` from one half** (quoted in the *Yuktibhāṣā*; the verses also stand in the
*Yuktidīpikā*, ch. II, vv. 293–294):
`π/8 = 1/2 − 1/(4²−1) − 1/(8²−1) − 1/(12²−1) − ⋯`. -/
theorem series_pi_div_eight_even :
    HasSum (fun k : ℕ => 1 / ((4 * (k : ℝ) + 4) ^ 2 - 1)) (1 / 2 - π / 8) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((4 * (k : ℝ) + 4) ^ 2 - 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    apply div_nonneg (by norm_num); nlinarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hmap : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id
  have h := (Real.tendsto_sum_pi_div_four).comp hmap
  have h2 : Tendsto (fun N : ℕ => (1 - S (2 * N + 1)) / 2) atTop (𝓝 ((1 - π / 4) / 2)) := by
    have := (h.const_sub 1).div_const 2
    simpa [S, Function.comp_def] using this
  have : 1 / 2 - π / 8 = (1 - π / 4) / 2 := by ring
  rw [this]
  refine h2.congr (fun N => ?_)
  rw [S_pairs']; ring

end Yukti.Madhava
