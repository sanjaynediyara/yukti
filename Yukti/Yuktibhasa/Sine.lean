import Mathlib
import Yukti.Yuktibhasa.Sankalita

/-!
# The *Yuktibhāṣā*'s proof of Mādhava's sine series

Mādhava stated, and Jyeṣṭhadeva's *Yuktibhāṣā* (Malayalam, c. 1530), chapter 7 (*jyānayana*,
"computing the sines"), derived the series

  `sin s = s − s³/3! + s⁵/5! − s⁷/7! + ⋯`

(in the text, for the *jyā* of an arc `s` in a circle of radius `R`: `jyā = s − s³/(3! R²) + ⋯`;
see `madhava_jya`). The derivation, as reconstructed in the modern literature (the explanatory
notes of K. Ramasubramanian, M. D. Srinivas and M. S. Sriram to K. V. Sarma's translation, 2008),
runs as follows. This file follows its outline and says where it departs from it.

## The argument, step by step

1. **Divide the arc.** Cut the arc `s` into `n` equal pieces `h = s/n`, with sines
   `sin h, sin 2h, …, sin nh = sin s`.
2. **Second differences are proportional to the sines.** The difference of successive
   sine-differences at `kh` is the sine at `kh` times a fixed number, the square of the full
   chord of one piece: `sin((k+1)h) − 2 sin(kh) + sin((k−1)h) = −(2 sin(h/2))² sin(kh)`
   (`second_difference`; the same for the cosine, `second_difference_cos`). The text gets this
   from similar triangles; here it is the addition formula.
3. **Sum twice.** Summing the second differences gives the first differences
   (`first_summation`); summing again gives the sine itself (`repeated_summation`), exactly,
   for every `N`:
   `sin(Nh) = N sin h − (2 sin(h/2))² · ∑_{k<N} (N − k) sin(kh)`.
   This is the *Yuktibhāṣā*'s summing twice: the sine of the whole arc is the arc's first
   approximation minus a doubly-summed correction built from the sines.
4. **Substitute, and substitute again.** The first approximation is "the sine is the arc"; more
   exactly, the sine never exceeds the arc (`sin_le_arc`). Put an approximation of the sines into
   the right side of step 3 and the sums become sums of powers, `∑ (N − k) kᵖ`, which the
   *saṅkalita* rule evaluates for large `n` (`tendsto_repeated_sum_pow`, built on
   `Yukti.Yuktibhasa.tendsto_sankalita`). Each substitution produces the next term:
   `s³/3!`, then `s⁵/5!`, and so on. The idea is the text's; the way the sums are evaluated
   here is not. Lean works with the sine alone and splits each sum as `N ∑ kᵖ − ∑ kᵖ⁺¹`, so
   that sums of powers do the work (`tendsto_weightedPowSum`). The *Yuktibhāṣā* derives the
   versine (*śara*) alongside the sine, and evaluates its sums as repeated summations of the
   integers (*vāra-saṅkalita*; `Yukti.Yuktibhasa.tendsto_varaSankalita`, which this file does
   not use). The limits are the same.
5. **Modern rigour: inequalities, not approximations.** Where the text treats what is left as
   negligible once `n` is very large, Lean keeps an inequality for every `n` and only then lets
   `n` grow. Because the correction in step 3 is *subtracted*, an upper bound for the sines
   gives a lower bound, and a lower bound an upper one. Starting from `sin u ≤ u`, this proves
   a property of the series that the text does not state: for `u ≥ 0`, the partial sums with an
   odd number of terms lie above the sine, those with an even number below
   (`madhava_sine_bracket`, from `sineBracket`).
6. **Conclusion.** So, for `u ≥ 0`, the error after `m ≥ 1` terms is at most the next term,
   `|sin u − (u − u³/3! + ⋯)| ≤ u^(2m+1)/(2m+1)!` (`sine_error`), which tends to `0`; since
   both sides are odd in `u`, the series sums to the sine for every real `s`
   (`madhava_sine_yuktibhasa`).

What is the text's and what is modern: steps 1–3 are the *Yuktibhāṣā*'s (with the addition
formula in place of its similar triangles in step 2), and so is the idea of step 4, though not
the way its sums are evaluated here; step 5 (carrying explicit inequalities through the limit,
and starting from `sin u ≤ u`) and the summability bookkeeping of step 6 are modern. The only
facts about the sine used are the addition formulas, `sin² + cos² = 1`, `cos ≤ 1`, and that the
sine has derivative cosine (through `sin t / t → 1` and the monotonicity of `t − sin t`). The
proof does **not** use Mathlib's sine series (`Real.hasSum_sin`, `Real.sin_eq_tsum`) or its
Taylor bounds for the sine (`Real.sin_bound`, `Real.abs_sin_sub_sum_range_le`). Mathlib does
define the sine through the complex exponential, which is a power series, and proves the
derivative of the sine from that series; so "without Mathlib's sine series" means that no theorem
stating the sine series or a Taylor bound for the sine is used, not that the proof avoids power
series altogether.
-/

namespace Yukti.Yuktibhasa

open Real Finset Filter Topology
open scoped Nat

noncomputable section

/-! ### Steps 2–3: second differences and repeated summation (exact) -/

/-- The square of the full chord of an arc `h` in a circle of radius `1`: `(2 sin(h/2))²`. -/
def chordSq (h : ℝ) : ℝ := (2 * sin (h / 2)) ^ 2

lemma chordSq_nonneg (h : ℝ) : 0 ≤ chordSq h := sq_nonneg _

/-- `cos h = 1 − (chord of h)²/2`. -/
lemma cos_eq_one_sub_chordSq (h : ℝ) : cos h = 1 - chordSq h / 2 := by
  have e : h = 2 * (h / 2) := by ring
  have p := sin_sq_add_cos_sq (h / 2)
  rw [chordSq]
  conv_lhs => rw [e]
  rw [cos_two_mul]
  linear_combination 2 * p

/-- **Step 2: second differences of sines are proportional to the sines.**
`sin(x + h) − 2 sin x + sin(x − h) = −(2 sin(h/2))² · sin x`. -/
theorem second_difference (x h : ℝ) :
    sin (x + h) - 2 * sin x + sin (x - h) = -chordSq h * sin x := by
  rw [sin_add, sin_sub, cos_eq_one_sub_chordSq h]; ring

/-- The same for the cosines (*koṭijyā*). -/
theorem second_difference_cos (x h : ℝ) :
    cos (x + h) - 2 * cos x + cos (x - h) = -chordSq h * cos x := by
  rw [cos_add, cos_sub, cos_eq_one_sub_chordSq h]; ring

/-- Step 2 at the `k`-th division point: `sin((k+1)h) − 2 sin(kh) + sin((k−1)h)` is
`−(2 sin(h/2))² sin(kh)`. -/
theorem second_difference_nat (k : ℕ) (h : ℝ) :
    sin (((k : ℝ) + 1) * h) - 2 * sin (k * h) + sin (((k : ℝ) - 1) * h) =
      -chordSq h * sin (k * h) := by
  rw [show ((k : ℝ) + 1) * h = k * h + h by ring, show ((k : ℝ) - 1) * h = k * h - h by ring]
  exact second_difference (k * h) h

/-- **Step 3a: the first summation.** The sine-difference after `N` pieces is the first
sine-difference less the chord-square times the sum of the sines so far. -/
theorem first_summation (h : ℝ) (N : ℕ) :
    sin (((N + 1 : ℕ) : ℝ) * h) - sin (N * h) =
      sin h - chordSq h * ∑ k ∈ range (N + 1), sin (k * h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd := second_difference (((N + 1 : ℕ) : ℝ) * h) h
    rw [Finset.sum_range_succ]
    have e1 : ((N + 1 + 1 : ℕ) : ℝ) * h = ((N + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
    have e2 : ((N + 1 : ℕ) : ℝ) * h - h = (N : ℝ) * h := by push_cast; ring
    rw [e1]
    rw [e2] at hd
    linear_combination hd + ih

/-- **Step 3b: summing again.** For every `N`, exactly:
`sin(Nh) = N sin h − (2 sin(h/2))² · ∑_{k<N} (N − k) sin(kh)`. -/
theorem repeated_summation (h : ℝ) (N : ℕ) :
    sin (N * h) = N * sin h - chordSq h * ∑ k ∈ range N, ((N : ℝ) - k) * sin (k * h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := first_summation h N
    have hsplit : ∑ k ∈ range (N + 1), (((N + 1 : ℕ) : ℝ) - k) * sin (k * h) =
        ∑ k ∈ range N, ((N : ℝ) - k) * sin (k * h) + ∑ k ∈ range (N + 1), sin (k * h) := by
      have : ∀ k ∈ range (N + 1), (((N + 1 : ℕ) : ℝ) - k) * sin (k * h) =
          ((N : ℝ) - k) * sin (k * h) + sin (k * h) := by
        intro k _; push_cast; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib,
        Finset.sum_range_succ (fun k : ℕ => ((N : ℝ) - k) * sin (k * h))]
      simp
    rw [hsplit]
    push_cast at h1 ⊢
    linear_combination ih + h1

/-! ### Step 4: the sums of powers in the limit -/

/-- Many small arcs and their sines: `n · sin(a/n) → a`. -/
lemma tendsto_nat_mul_sin_div (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * sin (a / n)) atTop (𝓝 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat a, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Set.mem_compl_singleton_iff.mpr (div_ne_zero ha this)
  have h2 := (Real.tendsto_sin_div_nhdsNE_zero.comp h1).const_mul a
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply]
  field_simp

/-- `n² · (2 sin(s/(2n)))² → s²`. -/
lemma tendsto_chordSq (s : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * chordSq (s / n)) atTop (𝓝 (s ^ 2)) := by
  have h := ((tendsto_nat_mul_sin_div (s / 2)).const_mul 2).pow 2
  have e : (2 * (s / 2)) ^ 2 = s ^ 2 := by ring
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [chordSq]
  rw [show s / n / 2 = s / 2 / n by ring]
  ring

/-- Sums of powers from `0`: `(0ᵠ + 1ᵠ + ⋯ + (n−1)ᵠ)/nᵠ⁺¹ → 1/(q+1)`, from the *saṅkalita*. -/
lemma tendsto_powSum (q : ℕ) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (k : ℝ) ^ q) / (n : ℝ) ^ (q + 1)) atTop
      (𝓝 (1 / ((q : ℝ) + 1))) := by
  have hs := tendsto_sankalita q
  have key : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) ^ q = sankalita q n + (0 : ℝ) ^ q - (n : ℝ) ^ q := by
    intro n
    have h1 := Finset.sum_range_succ (fun k : ℕ => (k : ℝ) ^ q) n
    have h2 := Finset.sum_range_succ' (fun k : ℕ => (k : ℝ) ^ q) n
    unfold sankalita
    push_cast at h2
    linarith
  have hz : Tendsto (fun n : ℕ => ((0 : ℝ) ^ q - (n : ℝ) ^ q) / (n : ℝ) ^ (q + 1)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => (0 : ℝ) ^ q / (n : ℝ) ^ (q + 1)) atTop (𝓝 0) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
      · simp [zero_pow hq.ne']
    have hB : Tendsto (fun n : ℕ => (n : ℝ) ^ q / (n : ℝ) ^ (q + 1)) atTop (𝓝 0) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    simpa [sub_div] using hA.sub hB
  have h := hs.add hz
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [key n]
  ring

/-- `(∑_{k<n} (n − k) kᵖ) / nᵖ⁺² → 1/((p+1)(p+2))`: the doubly-summed powers. -/
lemma tendsto_weightedPowSum (p : ℕ) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, ((n : ℝ) - k) * (k : ℝ) ^ p) / (n : ℝ) ^ (p + 2))
      atTop (𝓝 (1 / (((p : ℝ) + 1) * ((p : ℝ) + 2)))) := by
  have h := (tendsto_powSum p).sub (tendsto_powSum (p + 1))
  have e : 1 / ((p : ℝ) + 1) - 1 / (((p + 1 : ℕ) : ℝ) + 1) =
      1 / (((p : ℝ) + 1) * ((p : ℝ) + 2)) := by
    push_cast; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : ∑ k ∈ range n, ((n : ℝ) - k) * (k : ℝ) ^ p =
      n * ∑ k ∈ range n, (k : ℝ) ^ p - ∑ k ∈ range n, (k : ℝ) ^ (p + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  field_simp
  ring

/-- **Step 4: one substitution, in the limit.** Putting `(kh)ᵖ` for the sines in the correction
of step 3: `(2 sin(h/2))² · ∑_{k<n} (n − k)(kh)ᵖ → s^(p+2)/((p+1)(p+2))` as `n → ∞`, `h = s/n`. -/
theorem tendsto_repeated_sum_pow (s : ℝ) (p : ℕ) :
    Tendsto (fun n : ℕ => chordSq (s / n) * ∑ k ∈ range n, ((n : ℝ) - k) * ((k : ℝ) * (s / n)) ^ p)
      atTop (𝓝 (s ^ (p + 2) / (((p : ℝ) + 1) * ((p : ℝ) + 2)))) := by
  have h := ((tendsto_chordSq s).mul_const (s ^ p)).mul (tendsto_weightedPowSum p)
  have e : s ^ 2 * s ^ p * (1 / (((p : ℝ) + 1) * ((p : ℝ) + 2))) =
      s ^ (p + 2) / (((p : ℝ) + 1) * ((p : ℝ) + 2)) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ k ∈ range n, ((n : ℝ) - k) * ((k : ℝ) * (s / n)) ^ p =
      (s / n) ^ p * ∑ k ∈ range n, ((n : ℝ) - k) * (k : ℝ) ^ p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  generalize chordSq (s / n) = c
  generalize (∑ k ∈ range n, ((n : ℝ) - k) * (k : ℝ) ^ p) = W
  rw [div_pow]
  field_simp
  ring

/-! ### Step 5: the alternating bounds -/

/-- Mādhava's partial sum with `m` terms: `s − s³/3! + s⁵/5! − ⋯ ± s^(2m−1)/(2m−1)!`. -/
def sinePartial (m : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range m, (-1 : ℝ) ^ j * s ^ (2 * j + 1) / ((2 * j + 1)! : ℝ)

lemma sinePartial_succ' (m : ℕ) (s : ℝ) :
    sinePartial (m + 1) s =
      s - ∑ j ∈ range m, (-1 : ℝ) ^ j * s ^ (2 * j + 3) / ((2 * j + 3)! : ℝ) := by
  rw [sinePartial, Finset.sum_range_succ']
  have : ∀ j ∈ range m, (-1 : ℝ) ^ (j + 1) * s ^ (2 * (j + 1) + 1) / ((2 * (j + 1) + 1)! : ℝ) =
      -((-1 : ℝ) ^ j * s ^ (2 * j + 3) / ((2 * j + 3)! : ℝ)) := by
    intro j _
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_succ]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  have h0 : (-1 : ℝ) ^ 0 * s ^ (2 * 0 + 1) / ((2 * 0 + 1)! : ℝ) = s := by simp
  rw [h0]; ring

/-- **The arc is longer than its sine**: `sin u ≤ u` for `u ≥ 0`. (By monotonicity of
`u − sin u`, whose derivative `1 − cos u` is never negative.) -/
theorem sin_le_arc {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u := by
  have hd : ∀ x, HasDerivAt (fun x => x - sin x) (1 - cos x) x :=
    fun x => (hasDerivAt_id' x).sub (hasDerivAt_sin x)
  have hmono : Monotone (fun x => x - sin x) := by
    apply monotone_of_deriv_nonneg
    · intro x; exact (hd x).differentiableAt
    · intro x; rw [(hd x).deriv]; linarith [cos_le_one x]
  have h0 := hmono hu
  dsimp only at h0
  rw [sin_zero, sub_zero] at h0
  linarith

/-- The sine lies on the side of the `m`-term partial sum given by the sign `(−1)ᵐ`, at every
point `u ≥ 0`: for odd `m` the partial sum is above, for even `m` below. -/
def SineBracket (m : ℕ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → 0 ≤ (-1 : ℝ) ^ m * (sin u - sinePartial m u)

theorem sineBracket_one : SineBracket 1 := by
  intro u hu
  have : sinePartial 1 u = u := by simp [sinePartial]
  rw [this]
  have := sin_le_arc hu
  simp only [pow_one]
  linarith

/-- Push an inner sum outward: an algebraic rearrangement used in the step. -/
lemma swap_sums (c e : ℝ) (w x a : ℕ → ℝ) (m n : ℕ) (p : ℕ → ℕ) :
    c * ∑ k ∈ range n, w k * (e * ∑ j ∈ range m, a j * x k ^ p j) =
      e * ∑ j ∈ range m, a j * (c * ∑ k ∈ range n, w k * x k ^ p j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Step 5: one more substitution.** If the sine lies on one side of the `m`-term partial
sum everywhere on `[0, ∞)`, then, through the repeated summation of step 3, it lies on the other
side of the `(m+1)`-term partial sum. -/
theorem sineBracket_succ {m : ℕ} (hm : SineBracket m) : SineBracket (m + 1) := by
  intro s hs
  set a : ℕ → ℝ := fun j => (-1 : ℝ) ^ j / ((2 * j + 1)! : ℝ) with ha
  have hT : ∀ u, sinePartial m u = ∑ j ∈ range m, a j * u ^ (2 * j + 1) := by
    intro u; simp only [sinePartial, a]; exact Finset.sum_congr rfl fun j _ => by ring
  -- the bound for each `n`
  set R : ℕ → ℝ := fun n => (-1 : ℝ) ^ (m + 1) * ((n : ℝ) * sin (s / n)) +
      chordSq (s / n) * ∑ k ∈ range n, ((n : ℝ) - k) *
        ((-1 : ℝ) ^ m * sinePartial m (k * (s / n))) with hRdef
  have hle : ∀ᶠ n in atTop, R n ≤ (-1 : ℝ) ^ (m + 1) * sin s := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrs := repeated_summation (s / n) n
    rw [show (n : ℝ) * (s / n) = s by field_simp] at hrs
    have hterm : ∀ k ∈ range n, ((n : ℝ) - k) * ((-1 : ℝ) ^ m * sinePartial m (k * (s / n))) ≤
        ((n : ℝ) - k) * ((-1 : ℝ) ^ m * sin (k * (s / n))) := by
      intro k hk
      have hk' : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
      have hu : 0 ≤ (k : ℝ) * (s / n) := by positivity
      have hb := hm _ hu
      rw [mul_sub] at hb
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (chordSq_nonneg (s / n))
    have hexp : (-1 : ℝ) ^ (m + 1) * sin s = (-1 : ℝ) ^ (m + 1) * ((n : ℝ) * sin (s / n)) +
        chordSq (s / n) * ∑ k ∈ range n, ((n : ℝ) - k) * ((-1 : ℝ) ^ m * sin (k * (s / n))) := by
      rw [hrs, pow_succ]
      have : ∑ k ∈ range n, ((n : ℝ) - k) * ((-1 : ℝ) ^ m * sin (k * (s / n))) =
          (-1 : ℝ) ^ m * ∑ k ∈ range n, ((n : ℝ) - k) * sin (k * (s / n)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; ring
    rw [hexp]
    simp only [hRdef]
    linarith
  -- the limit of the bound
  have hR : Tendsto R atTop (𝓝 ((-1 : ℝ) ^ (m + 1) * s + (-1 : ℝ) ^ m *
      ∑ j ∈ range m, a j * (s ^ (2 * j + 1 + 2) /
        ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))))) := by
    have h1 := (tendsto_nat_mul_sin_div s).const_mul ((-1 : ℝ) ^ (m + 1))
    have h2 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ m * ∑ j ∈ range m, a j *
        (chordSq (s / n) * ∑ k ∈ range n, ((n : ℝ) - k) * ((k : ℝ) * (s / n)) ^ (2 * j + 1)))
        atTop (𝓝 ((-1 : ℝ) ^ m * ∑ j ∈ range m, a j * (s ^ (2 * j + 1 + 2) /
          ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))))) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro j _
      exact (tendsto_repeated_sum_pow s (2 * j + 1)).const_mul (a j)
    refine (h1.add h2).congr (fun n => ?_)
    simp only [hRdef, hT]
    rw [swap_sums]
  have hlim := le_of_tendsto hR hle
  -- identify the limit with the `(m+1)`-term partial sum
  have hval : (-1 : ℝ) ^ (m + 1) * s + (-1 : ℝ) ^ m *
      ∑ j ∈ range m, a j * (s ^ (2 * j + 1 + 2) /
        ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))) =
      (-1 : ℝ) ^ (m + 1) * sinePartial (m + 1) s := by
    rw [sinePartial_succ']
    have : ∀ j ∈ range m, a j * (s ^ (2 * j + 1 + 2) /
        ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))) =
        (-1 : ℝ) ^ j * s ^ (2 * j + 3) / ((2 * j + 3)! : ℝ) := by
      intro j _
      have e1 : (2 * j + 3)! = (2 * j + 3) * (2 * j + 2)! := Nat.factorial_succ (2 * j + 2)
      have e2 : (2 * j + 2)! = (2 * j + 2) * (2 * j + 1)! := Nat.factorial_succ (2 * j + 1)
      have hfac : ((2 * j + 3)! : ℝ) =
          ((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1)! : ℝ) := by
        rw [e1, e2]; push_cast; ring
      have hf : ((2 * j + 1)! : ℝ) ≠ 0 := by positivity
      simp only [a]
      rw [hfac]
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl this, pow_succ]
    ring
  rw [hval] at hlim
  rw [mul_sub]
  linarith

/-- The bracket holds for every number of terms `m ≥ 1`. -/
theorem sineBracket (m : ℕ) (hm : 1 ≤ m) : SineBracket m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact sineBracket_one
    · exact sineBracket_succ (ih h)

/-- **The partial sums bracket the sine.** For `u ≥ 0`, the partial sums of
`u − u³/3! + u⁵/5! − ⋯` with an even number of terms lie below `sin u`, and those with an odd
number of terms above it. (A property of the series proved here; the *Yuktibhāṣā* does not state
it.) -/
theorem madhava_sine_bracket (i : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    sinePartial (2 * i + 2) u ≤ sin u ∧ sin u ≤ sinePartial (2 * i + 1) u := by
  have h1 := sineBracket (2 * i + 2) (by omega) u hu
  have h2 := sineBracket (2 * i + 1) (by omega) u hu
  rw [show (-1 : ℝ) ^ (2 * i + 2) = 1 by rw [pow_succ, pow_succ, pow_mul]; norm_num] at h1
  rw [show (-1 : ℝ) ^ (2 * i + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at h2
  constructor <;> linarith

/-- The first two: for `u ≥ 0`, `u − u³/6 ≤ sin u ≤ u`. -/
theorem jya_first_bounds {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ sin u ∧ sin u ≤ u := by
  have h := madhava_sine_bracket 0 hu
  have e2 : sinePartial 2 u = u - u ^ 3 / 6 := by
    simp [sinePartial, Finset.sum_range_succ, Nat.factorial]; ring
  have e1 : sinePartial 1 u = u := by simp [sinePartial]
  simp only [mul_zero, zero_add] at h
  rw [e2, e1] at h
  exact h

/-! ### Step 6: the series -/

/-- **The error after `m` terms is at most the next term**: for `u ≥ 0` and `m ≥ 1`,
`|sin u − (u − u³/3! + ⋯)| ≤ u^(2m+1)/(2m+1)!`. -/
theorem sine_error (m : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    |sin u - sinePartial m u| ≤ u ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) := by
  have h1 := sineBracket m hm u hu
  have h2 := sineBracket (m + 1) (by omega) u hu
  have hs : sinePartial (m + 1) u =
      sinePartial m u + (-1 : ℝ) ^ m * (u ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) := by
    simp only [sinePartial, Finset.sum_range_succ]; ring
  have hB : 0 ≤ u ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) := by positivity
  rw [hs, pow_succ] at h2
  rw [abs_le]
  rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] at h1 h2 <;>
    simp only [one_mul, mul_one, neg_mul, mul_neg, neg_neg] at h1 h2 <;>
    constructor <;> linarith

lemma sinePartial_neg (m : ℕ) (u : ℝ) : sinePartial m (-u) = -sinePartial m u := by
  simp only [sinePartial, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Odd.neg_pow (odd_two_mul_add_one j)]; ring

/-- The same bound for every real `u`: `|sin u − (u − u³/3! + ⋯)| ≤ |u|^(2m+1)/(2m+1)!`, since
both the sine and its partial sums are odd. -/
theorem sine_error_abs (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    |sin u - sinePartial m u| ≤ |u| ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact sine_error m hm hu
  · have h := sine_error m hm (neg_nonneg.mpr hu)
    rw [sinePartial_neg, sin_neg,
      show -sin u - -sinePartial m u = -(sin u - sinePartial m u) by ring, abs_neg] at h
    rwa [abs_of_nonpos hu]

lemma tendsto_sinePartial_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun m => sinePartial m u) atTop (𝓝 (sin u)) := by
  have hb : Tendsto (fun m : ℕ => u ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop u).comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact sine_error m hm hu

/-- The partial sums tend to the sine, for every real `u`. -/
theorem tendsto_sinePartial (u : ℝ) : Tendsto (fun m => sinePartial m u) atTop (𝓝 (sin u)) := by
  rcases le_total 0 u with hu | hu
  · exact tendsto_sinePartial_nonneg hu
  · have h := (tendsto_sinePartial_nonneg (neg_nonneg.mpr hu)).neg
    simp only [sinePartial_neg, neg_neg, sin_neg] at h
    exact h

/-- **Mādhava's sine series, by the *Yuktibhāṣā*'s argument.** For every real `s`,
`s − s³/3! + s⁵/5! − ⋯` sums to `sin s`. Proved by second differences and repeated summation,
without Mathlib's theorems giving the sine series or Taylor bounds for the sine (Mathlib's sine
is itself defined from the exponential series; see the file header). -/
theorem madhava_sine_yuktibhasa (s : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * s ^ (2 * n + 1) / ↑(2 * n + 1)!) (sin s) := by
  have hsum : Summable fun n : ℕ => ‖(-1 : ℝ) ^ n * s ^ (2 * n + 1) / ↑(2 * n + 1)!‖ := by
    have h := (Real.summable_pow_div_factorial |s|).comp_injective
      (i := fun j : ℕ => 2 * j + 1) (fun a b hab => by simp at hab; omega)
    refine h.congr fun n => ?_
    simp [norm_div, norm_mul, norm_pow, Function.comp_apply]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  exact tendsto_sinePartial s

/-- The statement is exactly Mathlib's `Real.hasSum_sin`, proved here a different way. -/
example (s : ℝ) : HasSum (fun n : ℕ => (-1) ^ n * s ^ (2 * n + 1) / ↑(2 * n + 1)!) (sin s) :=
  Real.hasSum_sin s

/-- **In Mādhava's own terms**: for a circle of radius `R`, the sine (*jyā*) of an arc `s` is
`s − s³/(3! R²) + s⁵/(5! R⁴) − ⋯`. -/
theorem madhava_jya {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * s ^ (2 * n + 1) / ((2 * n + 1)! * R ^ (2 * n)))
      (R * sin (s / R)) := by
  have h := (madhava_sine_yuktibhasa (s / R)).mul_left R
  refine h.congr_fun fun n => ?_
  have hf : ((2 * n + 1)! : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp
  ring

end

end Yukti.Yuktibhasa
