import Yukti.Madhava.SineTable

/-!
# Mādhava's sine and cosine coefficients, and the two below their nearest value

Mādhava did not need a table to find a sine: he gave a *rule*. For an arc `s` (in arcminutes) of a
circle of radius `R`, with `q = 5400′` the quarter circle and `u = (s/q)²`,

  `R sin (s/R) ≈ s − (s/q)³ (c₃ − u (c₅ − u (c₇ − u (c₉ − u c₁₁))))`,
  `R − R cos (s/R) ≈ (s/q)² (c₂ − u (c₄ − u (c₆ − u (c₈ − u (c₁₀ − u c₁₂)))))`,

where `cⱼ = R (π/2)ʲ / j!`. This is the power series of sine and cosine, rearranged so that one only
ever multiplies by `(s/q)²`. In the source the second rule gives the versine (*śara*,
*utkramajyā*, `R − R cos`); `cosineRule` subtracts it from Mādhava's rounded radius `3437′44″48‴`
to give the cosine. So the `R` that leads `cosineRule` is that rounded radius, while the `R` in
`cⱼ` is the exact `10800/π`. The eleven numbers `cⱼ` are given in two *kaṭapayādi* verses, quoted
in Śaṅkara Vāriyar's *Yuktidīpikā* (its verses 2.437–2.438, in the commentary on chapter 2 of the
*Tantrasaṅgraha*):

* sine: `vidvān tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiraḥ nirviddhāṅganarendraruṅ`
  — `44‴, 33″06‴, 16′05″41‴, 273′57″47‴, 2220′39″40‴` for `j = 11, 9, 7, 5, 3`;
* versine (cosine): `stena strīpiśuna sugandhinaganud bhadrāṅgabhavyāsana mīnāṅgonarasiṃha
  unadhanakṛd bhureva` — `06‴, 05″12‴, 03′09″37‴, 071′43″24‴, 872′03″05‴, 4241′09″00‴` for
  `j = 12, 10, 8, 6, 4, 2`.

The decoded values are `Yukti.Madhava.sineCoeffs` and `Yukti.Madhava.cosineCoeffs` (in thirds).

## What is proved here

* `sineCoeffs_nearest`, `cosineCoeffs_nearest`: **nine of the eleven coefficients are the nearest
  third** to `R (π/2)ʲ / j!`, with the exact `R = 10800/π`.
* `vidvan_low`, `cosine_four_low`: the other two — `c₁₁ = 44‴` (true value `44.54‴`) and
  `c₄ = 872′03″05‴` (true value `…05.514‴`) — are **one third below** the nearest value.
* But `c₄` is a near-tie: its true value passes the rounding point by only `0.014‴`. Computed from
  Mādhava's own rounded radius `3437′44″48‴` (`c4_from_madhava_radius`), or from the verse's own
  `c₂` by the rule's step (`c4_from_verse_c2`), the verse's `…05‴` *is* the nearest third. Only
  `c₁₁ = 44‴` is below the nearest value on every reasonable computation.
* `sineRule_quadrant`, `cosineRule_quadrant`: with Mādhava's coefficients, the rules give
  **exactly** `R sin 90° = 3437′44″48‴` (his radius) and `R cos 90° = 0` (the versine rule gives
  the radius).
* `sineRule_nearest_quadrant`, `cosineRule_nearest_quadrant`: with the nearest coefficients
  instead (`45‴` and `…05‴ + 1‴`), each rule misses by exactly one third.

At 90° each rule is just an alternating sum of its numbers, so changing any one of them by a
third moves the result by a third. Measured against the exact radius, each verse's list differs
from the list of nearest thirds in one entry, and that change is what makes its rule exact at 90°.
One reading is that the last digits were adjusted so that the rules come out exact at the end of
the quadrant. It is only a reading, and there are others: both true values lie unusually close to
a rounding point (`44.54` and `…05.514`), which is where ordinary computing slips happen; `c₄` is
the nearest third anyway on Mādhava's own radius. Folding the first neglected terms of the series
into the last coefficient at 90° gives `c₁₁ − c₁₃ + c₁₅ = 43.84‴`, whose nearest third is `44‴`
(`tail_folded`); but that is the same 90° condition worked with unrounded numbers, so it is not a
separate test of the reading. Folded in for the best fit over the whole quadrant instead, the tail
would also give `44‴` (about `43.90‴` by least squares in the arc; computed numerically, not
proved). The value `44` does not tell these apart. The arithmetic is proved; the intent is not
something Lean can check.

* `sineRule_accurate`: for every arc in the quadrant, Mādhava's sine rule with the verse
  coefficients is within **3 thirds of arc** of the true `R sin`. This is what the proof's error
  budget gives, not a sharp bound: computed numerically, the error never exceeds about `0.37‴`.
-/

open Finset Real

namespace Yukti.Madhava

/-- The true coefficient `R (π/2)ʲ / j!`, in thirds of arc (`R = 10800/π` arcminutes). -/
noncomputable def coef (j : ℕ) : ℝ := Rth * (π / 2) ^ j / j.factorial

/-- A rational lower bound for `coef j` (for `j ≥ 1`). -/
def cLo (j : ℕ) : ℚ := 38880000 * piLo ^ (j - 1) / (2 ^ j * j.factorial)

/-- A rational upper bound for `coef j` (for `j ≥ 1`). -/
def cHi (j : ℕ) : ℚ := 38880000 * piHi ^ (j - 1) / (2 ^ j * j.factorial)

theorem coef_eq (j : ℕ) (hj : 1 ≤ j) :
    coef j = 38880000 * π ^ (j - 1) / (2 ^ j * j.factorial) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [coef, Rth, Nat.add_sub_cancel, div_pow]
  field_simp
  ring

theorem coef_bounds (j : ℕ) (hj : 1 ≤ j) : (cLo j : ℝ) ≤ coef j ∧ coef j ≤ (cHi j : ℝ) := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hlo0 : (0 : ℝ) ≤ piLo := by norm_num [piLo]
  rw [coef_eq j hj]
  simp only [cLo, cHi]
  push_cast
  constructor
  · gcongr
  · gcongr

/-- Exact-arithmetic comparisons for the sine coefficients `j = 3, 5, 7, 9`. -/
theorem sine_checks : ∀ i < 4,
    (sineCoeffs.getD i 0 : ℚ) - 1 / 2 < cLo (2 * i + 3) ∧
      cHi (2 * i + 3) < (sineCoeffs.getD i 0 : ℚ) + 1 / 2 := by
  decide +kernel

/-- Exact-arithmetic comparisons for the cosine coefficients `j = 2, 6, 8, 10, 12`. -/
theorem cosine_checks : ∀ i < 6, i ≠ 1 →
    (cosineCoeffs.getD i 0 : ℚ) - 1 / 2 < cLo (2 * i + 2) ∧
      cHi (2 * i + 2) < (cosineCoeffs.getD i 0 : ℚ) + 1 / 2 := by
  decide +kernel

theorem vidvan_checks : (44 : ℚ) + 1 / 2 < cLo 11 ∧ cHi 11 < 45 := by decide +kernel

theorem cosine_four_checks : (3139385 : ℚ) + 1 / 2 < cLo 4 ∧ cHi 4 < 3139386 := by
  decide +kernel

/-- From rational brackets to a statement about the true coefficient. -/
theorem near_of_checks {c : ℚ} {j : ℕ} (hj : 1 ≤ j) {a b : ℚ}
    (h : c + a < cLo j ∧ cHi j < c + b) : (c : ℝ) + a < coef j ∧ coef j < (c : ℝ) + b := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := coef_bounds j hj
  have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  push_cast at h1' h2'
  constructor <;> linarith

/-- **Four of the five sine coefficients are the nearest third.** For `j = 3, 5, 7, 9` the
coefficient in the verse *vidvān tunnabala…* differs from the true `R (π/2)ʲ / j!` by less than
half a third of arc. -/
theorem sineCoeffs_nearest : ∀ i < 4,
    |(sineCoeffs.getD i 0 : ℝ) - coef (2 * i + 3)| < 1 / 2 := by
  intro i hi
  obtain ⟨h1, h2⟩ := sine_checks i hi
  have := near_of_checks (c := (sineCoeffs.getD i 0 : ℚ)) (a := -1 / 2) (b := 1 / 2)
    (j := 2 * i + 3) (by omega) ⟨by linarith, by linarith⟩
  push_cast at this
  rw [abs_sub_lt_iff]; constructor <;> linarith [this.1, this.2]

/-- **The coefficient *vidvān* is one third below the nearest value.** The verse gives `c₁₁ = 44‴`,
but `R (π/2)¹¹ / 11! = 44.54‴`: more than half a third above `44`, so the nearest third is `45‴`. -/
theorem vidvan_low : sineCoeffs.getD 4 0 = 44 ∧ 1 / 2 < coef 11 - 44 ∧ coef 11 - 44 < 1 := by
  refine ⟨by decide, ?_⟩
  have := near_of_checks (c := 44) (a := 1 / 2) (b := 1) (j := 11) (by norm_num)
    ⟨by have := vidvan_checks.1; linarith,
     by have := vidvan_checks.2; linarith⟩
  push_cast at this
  constructor <;> linarith [this.1, this.2]

/-- **Five of the six cosine coefficients are the nearest third.** For `j = 2, 6, 8, 10, 12` the
coefficient in the verse *stena strīpiśuna…* differs from the true `R (π/2)ʲ / j!` by less than
half a third of arc. -/
theorem cosineCoeffs_nearest : ∀ i < 6, i ≠ 1 →
    |(cosineCoeffs.getD i 0 : ℝ) - coef (2 * i + 2)| < 1 / 2 := by
  intro i hi h1
  obtain ⟨c1, c2⟩ := cosine_checks i hi h1
  have := near_of_checks (c := (cosineCoeffs.getD i 0 : ℚ)) (a := -1 / 2) (b := 1 / 2)
    (j := 2 * i + 2) (by omega) ⟨by linarith, by linarith⟩
  push_cast at this
  rw [abs_sub_lt_iff]; constructor <;> linarith [this.1, this.2]

/-- **The cosine coefficient `c₄`, against the exact radius.** The verse gives `872′03″05‴`, but
with `R = 10800/π` exactly, `R (π/2)⁴ / 4! = 872′03″05.514‴`, so the nearest third is `…06‴`. This
is a near-tie (`0.014‴` past the rounding point): see `c4_from_madhava_radius` and
`c4_from_verse_c2`, by which the verse's value is the nearest third. -/
theorem cosine_four_low :
    cosineCoeffs.getD 1 0 = 3139385 ∧ 1 / 2 < coef 4 - 3139385 ∧ coef 4 - 3139385 < 1 := by
  refine ⟨by decide, ?_⟩
  have := near_of_checks (c := 3139385) (a := 1 / 2) (b := 1) (j := 4) (by norm_num)
    ⟨by have := cosine_four_checks.1; linarith,
     by have := cosine_four_checks.2; linarith⟩
  push_cast at this
  constructor <;> linarith [this.1, this.2]

/-! ### The rules at the end of the quadrant -/

/-- Mādhava's sine rule with an arbitrary list of five coefficients (in thirds). -/
def sineRuleWith (cs : List Nat) (s : ℚ) : ℚ :=
  let c := fun i => ((cs.getD i 0 : Nat) : ℚ) / 3600
  let q : ℚ := 5400
  let u := (s / q) ^ 2
  s - (s / q) ^ 3 * (c 0 - u * (c 1 - u * (c 2 - u * (c 3 - u * c 4))))

/-- Mādhava's cosine rule with an arbitrary list of six coefficients (in thirds). -/
def cosineRuleWith (cs : List Nat) (s : ℚ) : ℚ :=
  let c := fun i => ((cs.getD i 0 : Nat) : ℚ) / 3600
  let q : ℚ := 5400
  let u := (s / q) ^ 2
  (radius : ℚ) / 3600 - u * (c 0 - u * (c 1 - u * (c 2 - u * (c 3 - u * (c 4 - u * c 5)))))

theorem sineRuleWith_verse : sineRuleWith sineCoeffs = sineRule := rfl

theorem cosineRuleWith_verse : cosineRuleWith cosineCoeffs = cosineRule := rfl

/-- The sine coefficients rounded to the *nearest* third: the verse's, with `45‴` for `44‴`. -/
def sineCoeffsNearest : List Nat := [7994380, 986267, 57941, 1986, 45]

/-- The cosine coefficients rounded to the *nearest* third: the verse's, with `3139386‴` for
`3139385‴`. -/
def cosineCoeffsNearest : List Nat := [15268140, 3139386, 258204, 11377, 312, 6]

/-- `sineCoeffsNearest` really is the list of nearest thirds. -/
theorem sineCoeffsNearest_nearest : ∀ i < 5,
    |(sineCoeffsNearest.getD i 0 : ℝ) - coef (2 * i + 3)| < 1 / 2 := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have h := sineCoeffs_nearest i hi
    have e : sineCoeffsNearest.getD i 0 = sineCoeffs.getD i 0 := by
      have : ∀ i < 4, sineCoeffsNearest.getD i 0 = sineCoeffs.getD i 0 := by decide
      exact this i hi
    rwa [e]
  · obtain ⟨-, h1, h2⟩ := vidvan_low
    have e : (sineCoeffsNearest.getD 4 0 : ℝ) = 45 := by norm_num [sineCoeffsNearest]
    rw [e, abs_sub_lt_iff]; constructor <;> linarith

/-- `cosineCoeffsNearest` really is the list of nearest thirds. -/
theorem cosineCoeffsNearest_nearest : ∀ i < 6,
    |(cosineCoeffsNearest.getD i 0 : ℝ) - coef (2 * i + 2)| < 1 / 2 := by
  intro i hi
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨-, h1, h2⟩ := cosine_four_low
    have e : (cosineCoeffsNearest.getD 1 0 : ℝ) = 3139386 := by norm_num [cosineCoeffsNearest]
    rw [e, abs_sub_lt_iff]; constructor <;> linarith
  · have h := cosineCoeffs_nearest i hi h1
    have e : cosineCoeffsNearest.getD i 0 = cosineCoeffs.getD i 0 := by
      have : ∀ i < 6, i ≠ 1 → cosineCoeffsNearest.getD i 0 = cosineCoeffs.getD i 0 := by decide
      exact this i hi h1
    rwa [e]

/-- **With the verse's coefficients, the sine rule returns Mādhava's radius exactly at 90°.**
At `s = 5400′` the rule gives `3437′44″48‴ = R`, the last entry of his sine table. -/
theorem sineRule_quadrant : sineRule 5400 = (radius : ℚ) / 3600 := by
  norm_num [sineRule, sineCoeffs, radius]

/-- **With the verse's coefficients, the cosine rule returns exactly `0` at 90°.** Equivalently,
the verse's versine rule returns exactly the radius:
`4241′09″00‴ − 872′03″05‴ + 71′43″24‴ − 3′09″37‴ + 5″12‴ − 6‴ = 3437′44″48‴`. -/
theorem cosineRule_quadrant : cosineRule 5400 = 0 := by
  norm_num [cosineRule, cosineCoeffs, radius]

/-- **With the nearest coefficients, the sine rule falls one third short of Mādhava's radius at
90°:** it gives `3437′44″47‴` instead of `3437′44″48‴`. -/
theorem sineRule_nearest_quadrant :
    sineRuleWith sineCoeffsNearest 5400 = (radius : ℚ) / 3600 - 1 / 3600 := by
  norm_num [sineRuleWith, sineCoeffsNearest, radius]

/-- **With the nearest coefficients, the cosine rule gives one third (`1‴`) instead of `0` at
90°:** the versine rule falls one third short of the radius. -/
theorem cosineRule_nearest_quadrant :
    cosineRuleWith cosineCoeffsNearest 5400 = 1 / 3600 := by
  norm_num [cosineRuleWith, cosineCoeffsNearest, radius]


/-! ### Mādhava's sine rule is accurate across the whole quadrant -/

/-- Each term of the sine series at `θ = u · 90°`, scaled by `R = 10800/π`, is `uʲ · cⱼ`
(in arcminutes; `coef` is in thirds). -/
theorem term_eq (u : ℝ) (j : ℕ) :
    (10800 / π) * ((u * (π / 2)) ^ j / (j.factorial : ℝ)) = u ^ j * coef j / 3600 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp only [coef, Rth, mul_pow]
  field_simp

/-- The sine rule with the verse's numbers written out. -/
theorem sineRule_cast (s : ℚ) :
    ((sineRule s : ℚ) : ℝ) = (s : ℝ) - ((s : ℝ) / 5400) ^ 3 *
      (7994380 / 3600 - ((s : ℝ) / 5400) ^ 2 *
      (986267 / 3600 - ((s : ℝ) / 5400) ^ 2 * (57941 / 3600 - ((s : ℝ) / 5400) ^ 2 *
      (1986 / 3600 - ((s : ℝ) / 5400) ^ 2 * (44 / 3600))))) := by
  simp [sineRule, sineCoeffs]

/-- The coefficient of the first neglected term, `R (π/2)¹³/13! ≈ 0.70‴`, is under one third of
arc (`1‴`). -/
theorem coef13_lt : coef 13 < 1 := by
  have h := (coef_bounds 13 (by norm_num)).2
  have c : cHi 13 < 1 := by decide +kernel
  have c' := (Rat.cast_lt (K := ℝ)).mpr c
  push_cast at c'
  linarith

theorem coef_nonneg (j : ℕ) : 0 ≤ coef j := by
  have := Real.pi_pos
  unfold coef Rth; positivity

theorem coef_one : coef 1 = 19440000 := by
  rw [coef_eq 1 le_rfl]; norm_num

lemma abs_mul_le_of {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : |b| < c) : |a * b| < c := by
  rw [abs_mul, abs_of_nonneg ha0]
  have := abs_nonneg b
  nlinarith

/-- **Mādhava's sine rule is good to three thirds of arc everywhere in the quadrant.** For every
arc `s` between `0′` and `5400′` (`0°` to `90°`), the rule `sineRule` with the coefficients of the
verse *vidvān tunnabala…* differs from the true R-sine `(10800/π) · sin (s · π/10800)` by less than
`3‴` — under one part in four million of the radius. (The error comes from rounding the five
coefficients to thirds and from stopping the series at the eleventh power.) The `3‴` is what the
proof's error budget gives, not the rule's actual error: computed numerically, that never exceeds
about `0.37‴`, and is largest at 90°, where it is the gap between the rounded radius `3437′44″48‴`
and `10800/π`. -/
theorem sineRule_accurate (s : ℚ) (h0 : 0 ≤ s) (h1 : s ≤ 5400) :
    |((sineRule s : ℚ) : ℝ) - (10800 / π) * sin (s * π / 10800)| < 3 / 3600 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  set u : ℝ := (s : ℝ) / 5400 with hu
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast h0) (by norm_num)
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by norm_num)]; exact_mod_cast h1
  have hθ : (s : ℝ) * π / 10800 = u * (π / 2) := by rw [hu]; ring
  rw [hθ]
  have hx0 : 0 ≤ u * (π / 2) := by positivity
  have hx2 : u * (π / 2) ≤ 2 := by nlinarith
  have hlow := Antitone.alternating_series_le_tendsto (tendsto_sin_sum _)
    (sin_term_antitone hx0 hx2) 3
  have hup := Antitone.tendsto_le_alternating_series (tendsto_sin_sum _)
    (sin_term_antitone hx0 hx2) 3
  have hK : 0 < 10800 / π := by positivity
  have hlow' := mul_le_mul_of_nonneg_left hlow hK.le
  have hup' := mul_le_mul_of_nonneg_left hup hK.le
  rw [Finset.mul_sum] at hlow' hup'
  simp only [show 2 * 3 = 6 from rfl, show 2 * 3 + 1 = 7 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, mul_left_comm (10800 / π) ((-1 : ℝ) ^ _), term_eq] at hlow' hup'
  norm_num at hlow' hup'
  rw [sineRule_cast, ← hu, coef_one] at *
  have hs : (s : ℝ) = 5400 * u := by rw [hu]; ring
  rw [hs]
  -- coefficient errors
  have e3 := (sineCoeffs_nearest 0 (by norm_num))
  have e5 := (sineCoeffs_nearest 1 (by norm_num))
  have e7 := (sineCoeffs_nearest 2 (by norm_num))
  have e9 := (sineCoeffs_nearest 3 (by norm_num))
  obtain ⟨-, e11a, e11b⟩ := vidvan_low
  norm_num [sineCoeffs] at e3 e5 e7 e9
  have p3 := abs_mul_le_of (pow_nonneg hu0 3) (pow_le_one₀ hu0 hu1) e3
  have p5 := abs_mul_le_of (pow_nonneg hu0 5) (pow_le_one₀ hu0 hu1) e5
  have p7 := abs_mul_le_of (pow_nonneg hu0 7) (pow_le_one₀ hu0 hu1) e7
  have p9 := abs_mul_le_of (pow_nonneg hu0 9) (pow_le_one₀ hu0 hu1) e9
  have p11 : 0 ≤ u ^ 11 * (coef 11 - 44) := mul_nonneg (pow_nonneg hu0 11) (by linarith)
  have p11' : u ^ 11 * (coef 11 - 44) ≤ 1 := by
    have := pow_le_one₀ (n := 11) hu0 hu1
    nlinarith [pow_nonneg hu0 11]
  have t13 : u ^ 13 * coef 13 < 1 := by
    have := pow_le_one₀ (n := 13) hu0 hu1
    nlinarith [coef13_lt, coef_nonneg 13, pow_nonneg hu0 13]
  have t13' : 0 ≤ u ^ 13 * coef 13 := mul_nonneg (pow_nonneg hu0 13) (coef_nonneg 13)
  rw [abs_lt] at p3 p5 p7 p9 ⊢
  constructor <;> nlinarith [p3, p5, p7, p9, p11, p11', t13, t13', hlow', hup']

/-! ## How robust the two "low" coefficients are -/

/-- **On Mādhava's own radius, the verse's `c₄` is the nearest third.** With his rounded radius
`3437′44″48‴` in place of the exact `10800/π`, `R (π/2)⁴ / 4!` is `…05.42‴`, within half a third of
the verse's `872′03″05‴`. -/
theorem c4_from_madhava_radius :
    |(radius : ℝ) * (π / 2) ^ 4 / 24 - 3139385| < 1 / 2 := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpos : (0:ℝ) < piLo := by norm_num [piLo]
  have h1 : (piLo : ℝ) ^ 4 < π ^ 4 := by gcongr
  have h2 : π ^ 4 < (piHi : ℝ) ^ 4 := by
    have := Real.pi_pos
    gcongr
  simp only [piLo, piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_sub_lt_iff]
  simp only [radius]
  push_cast
  constructor <;> nlinarith [h1, h2]

/-- **From the verse's own `c₂`, the verse's `c₄` is the nearest third.** The rule builds each
coefficient from the one before: multiply by `(π/2)²` and divide by `4² − 4 = 12`. Applied to the
verse's rounded `c₂ = 4241′09″00‴`, that gives `…05.45‴`, within half a third of the verse's
`872′03″05‴`. (Observed by a reviewer of this library.) -/
theorem c4_from_verse_c2 :
    |(15268140 : ℝ) * (π / 2) ^ 2 / 12 - 3139385| < 1 / 2 := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpos : (0:ℝ) < piLo := by norm_num [piLo]
  have h1 : (piLo : ℝ) ^ 2 < π ^ 2 := by gcongr
  have h2 : π ^ 2 < (piHi : ℝ) ^ 2 := by
    have := Real.pi_pos
    gcongr
  simp only [piLo, piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_sub_lt_iff]
  constructor <;> nlinarith [h1, h2]

/-- **`44‴` is also the last coefficient with the tail folded in at 90°.** The sine rule stops at
the term in `s¹¹`. Folding the first two neglected terms into the last coefficient at the end of
the quadrant gives `c₁₁ − c₁₃ + c₁₅ = 43.84‴`, whose nearest third is the verse's `44‴`. This is
the condition "exact at 90°" worked with unrounded numbers (at 90° the rule is an alternating sum
of its coefficients, and the whole alternating tail is what the last one must absorb), so it agrees
with `sineRule_quadrant` rather than offering a separate explanation of the verse's value. -/
theorem tail_folded :
    |coef 11 - coef 13 + coef 15 - 44| < 1 / 2 := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hp := Real.pi_pos
  have hpos : (0:ℝ) < piLo := by norm_num [piLo]
  have a1 : (piLo : ℝ) ^ 10 < π ^ 10 := by gcongr
  have a2 : π ^ 10 < (piHi : ℝ) ^ 10 := by gcongr
  have b1 : (piLo : ℝ) ^ 12 < π ^ 12 := by gcongr
  have b2 : π ^ 12 < (piHi : ℝ) ^ 12 := by gcongr
  have d1 : (piLo : ℝ) ^ 14 < π ^ 14 := by gcongr
  have d2 : π ^ 14 < (piHi : ℝ) ^ 14 := by gcongr
  have e11 : coef 11 = 3600 * 10800 * π ^ 10 / (2 ^ 11 * 39916800) := by
    simp only [coef, Rth, Nat.factorial]; field_simp; ring
  have e13 : coef 13 = 3600 * 10800 * π ^ 12 / (2 ^ 13 * 6227020800) := by
    simp only [coef, Rth, Nat.factorial]; field_simp; ring
  have e15 : coef 15 = 3600 * 10800 * π ^ 14 / (2 ^ 15 * 1307674368000) := by
    simp only [coef, Rth, Nat.factorial]; field_simp; ring
  rw [e11, e13, e15]
  simp only [piLo, piHi] at a1 a2 b1 b2 d1 d2
  push_cast at a1 a2 b1 b2 d1 d2
  rw [abs_sub_lt_iff]
  constructor <;> nlinarith [a1, a2, b1, b2, d1, d2]

end Yukti.Madhava
