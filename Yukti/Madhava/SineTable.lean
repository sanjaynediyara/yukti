import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Yukti.Madhava.Data

/-!
# How accurate is Mādhava's sine table?

Mādhava of Saṅgamagrāma (c. 1340–1425) gave the sines of the 24 angles `3¾°, 7½°, …, 90°` in six
verses beginning

> śreṣṭhaṃ nāma variṣṭhānāṃ himādrir vedabhāvanaḥ …

Each quarter-verse hides one number in the *kaṭapayādi* code: eight syllables, read right to left,
give arcminutes, arcseconds and thirds (`1‴ = 1/60″`). The numbers are *R-sines*: `R · sin θ`
for a circle whose circumference is `21600′`, so `R = 10800/π ≈ 3437′44″48‴`. The verses survive in
Nīlakaṇṭha Somayājī's *Āryabhaṭīyabhāṣya* and Śaṅkara Vāriyar's *Laghuvivṛti* (on
*Tantrasaṅgraha* 2; Trivandrum Sanskrit Series 188, p. 19). The work of Mādhava's that contained
them has not been found, though a few of his other works survive. The decoded numbers are
`Yukti.Madhava.sineTable`, in thirds; `Yukti.Verses.SineTable` proves the verses decode to them.

## What is proved here

* `sineTable_nearest`: **23 of the 24 entries are the nearest third** to the true value
  `R · sin θ` — the error is less than half a third of arc, about one part in twenty-five million
  of the radius.
* `sineTable_fifteen_low`: the exception is `R sin 15° = 889′45″15‴`. The true value is
  `889′45″15.61‴`, so the nearest third is `16‴`: the entry is **one third below the nearest
  value** (and `0.61‴` below the true one).
* `sineTable_last_eq_radius`, `radius_nearest`: the last entry, `R sin 90° = 3437′44″48‴`, is the
  radius itself, and it is the nearest third to `10800/π` arcminutes.

The closest call is `R sin 37½° = 2092′46″03‴`: the true value is `2092′46″03.4923‴`, inside the
rounding limit by less than a hundredth of a third. To settle it the proof needs `sin` to about ten
significant figures.

## How

For `0 ≤ x ≤ 2` the terms of the sine series `x − x³/3! + x⁵/5! − …` decrease, so its partial
sums alternately undershoot and overshoot `sin x` (`sinSum_le_sin`, `sin_le_sinSum`) — this is the
same series Mādhava himself gave. With `π` pinned between two rationals (from Mathlib's twenty-digit
bounds) and `sin` increasing on `[0, π/2]`, every entry is squeezed between two rational numbers,
`lo k` and `hi k`, which the kernel then compares with the table by exact arithmetic.
-/

open Finset Real

namespace Yukti.Madhava

/-- The radius of Mādhava's circle, `R = 10800/π` arcminutes, measured in thirds of arc. -/
noncomputable def Rth : ℝ := 3600 * (10800 / π)

/-- The first `n` terms of the sine series `x − x³/3! + x⁵/5! − …`, computed exactly in `ℚ`. -/
def sinSum (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℚ))

/-- A rational number just below `π`: `3.1415926535897`. -/
def piLo : ℚ := 31415926535897 / 10 ^ 13

/-- A rational number just above `π`: `3.1415926535898`. -/
def piHi : ℚ := 31415926535898 / 10 ^ 13

theorem piLo_lt_pi : (piLo : ℝ) < π := by
  have := Real.pi_gt_d20; simp only [piLo]; push_cast; linarith [this]

theorem pi_lt_piHi : π < (piHi : ℝ) := by
  have := Real.pi_lt_d20; simp only [piHi]; push_cast; linarith [this]

/-! ### The sine series squeezes `sin` -/

/-- For `0 ≤ x ≤ 2` the terms `x^(2i+1)/(2i+1)!` of the sine series decrease. -/
theorem sin_term_antitone {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    Antitone (fun i : ℕ => x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hf : ((2 * (i + 1) + 1).factorial : ℝ) =
      (2 * i + 3) * (2 * i + 2) * ((2 * i + 1).factorial : ℝ) := by
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast; ring
  rw [hf, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, pow_add]
  have hfp : (0 : ℝ) < ((2 * i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hx2 : x ^ 2 ≤ (2 * i + 3) * (2 * i + 2) := by
    have : x ^ 2 ≤ 4 := by nlinarith
    have : (4 : ℝ) ≤ (2 * i + 3) * (2 * i + 2) := by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
    linarith
  rw [div_le_div_iff₀ (by positivity) hfp]
  have hp : 0 ≤ x ^ (2 * i + 1) := pow_nonneg h0 _
  calc x ^ (2 * i + 1) * x ^ 2 * ((2 * i + 1).factorial : ℝ)
      ≤ x ^ (2 * i + 1) * ((2 * i + 3) * (2 * i + 2)) * ((2 * i + 1).factorial : ℝ) := by
        gcongr
    _ = x ^ (2 * i + 1) * ((2 * ↑i + 3) * (2 * ↑i + 2) * ((2 * i + 1).factorial : ℝ)) := by
        ring

theorem tendsto_sin_sum (x : ℝ) :
    Filter.Tendsto
      (fun n => ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)))
      Filter.atTop (nhds (sin x)) := by
  have := (Real.hasSum_sin x).tendsto_sum_nat
  simpa [mul_div_assoc] using this

theorem sinSum_cast (n : ℕ) (x : ℚ) :
    ((sinSum n x : ℚ) : ℝ) =
      ∑ i ∈ range n, (-1) ^ i * ((x : ℝ) ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  simp [sinSum]

/-- An even number of terms of the sine series undershoots `sin x` (for `0 ≤ x ≤ 2`). -/
theorem sinSum_le_sin {x : ℚ} (h0 : 0 ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ 2) (k : ℕ) :
    ((sinSum (2 * k) x : ℚ) : ℝ) ≤ sin x := by
  rw [sinSum_cast]
  exact Antitone.alternating_series_le_tendsto (tendsto_sin_sum _) (sin_term_antitone h0 h2) k

/-- An odd number of terms of the sine series overshoots `sin x` (for `0 ≤ x ≤ 2`). -/
theorem sin_le_sinSum {x : ℚ} (h0 : 0 ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ 2) (k : ℕ) :
    sin x ≤ ((sinSum (2 * k + 1) x : ℚ) : ℝ) := by
  rw [sinSum_cast]
  exact Antitone.tendsto_le_alternating_series (tendsto_sin_sum _) (sin_term_antitone h0 h2) k

/-! ### Rational brackets for each entry -/

/-- A rational lower bound for `R · sin ((k+1) · 3¾°)`, in thirds. -/
def lo (k : ℕ) : ℚ := 38880000 * sinSum 8 ((k + 1) * piLo / 48) / piHi

/-- A rational upper bound for `R · sin ((k+1) · 3¾°)`, in thirds (valid for `k ≤ 22`). -/
def hi (k : ℕ) : ℚ := 38880000 * sinSum 9 ((k + 1) * piHi / 48) / piLo

theorem Rth_mul_sin (x : ℝ) : Rth * sin x = 38880000 * sin x / π := by
  unfold Rth; ring

/-- For the first 23 angles, `lo k ≤ R sin θₖ ≤ hi k`. -/
theorem entry_bounds (k : ℕ) (hk : k ≤ 22) :
    (lo k : ℝ) ≤ Rth * sin ((k + 1) * π / 48) ∧
      Rth * sin ((k + 1) * π / 48) ≤ (hi k : ℝ) := by
  have hkr : (k : ℝ) ≤ 22 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hloq : (3 : ℝ) ≤ piLo := by simp only [piLo]; norm_num
  have hhiq : (piHi : ℝ) ≤ 16 / 5 := by simp only [piHi]; norm_num
  have h23 : 23 * (piHi : ℝ) ≤ 24 * piLo := by simp only [piHi, piLo]; norm_num
  set x : ℝ := (k + 1) * π / 48 with hx
  have hyc : ((((k : ℚ) + 1) * piLo / 48 : ℚ) : ℝ) = (k + 1) * (piLo : ℝ) / 48 := by push_cast; ring
  have hyc' : ((((k : ℚ) + 1) * piHi / 48 : ℚ) : ℝ) = (k + 1) * (piHi : ℝ) / 48 := by
    push_cast; ring
  have hpi0 : 0 < π := Real.pi_pos
  have hsx : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
    rw [hx]; nlinarith)
  constructor
  · -- lower bound
    have h0 : 0 ≤ ((((k : ℚ) + 1) * piLo / 48 : ℚ) : ℝ) := by rw [hyc]; positivity
    have h2 : ((((k : ℚ) + 1) * piLo / 48 : ℚ) : ℝ) ≤ 2 := by rw [hyc]; nlinarith
    have hs := sinSum_le_sin h0 h2 4
    rw [show 2 * 4 = 8 from rfl] at hs
    have hmono : sin ((k + 1) * (piLo : ℝ) / 48) ≤ sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by rw [hx]; nlinarith)
        (by rw [hx]; gcongr)
    rw [hyc] at hs
    rw [Rth_mul_sin]
    simp only [lo]; push_cast
    calc 38880000 * ((sinSum 8 ((k + 1) * piLo / 48) : ℚ) : ℝ) / (piHi : ℝ)
        ≤ 38880000 * sin x / (piHi : ℝ) := by
          gcongr
          all_goals linarith
      _ ≤ 38880000 * sin x / π := by gcongr
  · -- upper bound
    have h0 : 0 ≤ ((((k : ℚ) + 1) * piHi / 48 : ℚ) : ℝ) := by rw [hyc']; nlinarith
    have h2 : ((((k : ℚ) + 1) * piHi / 48 : ℚ) : ℝ) ≤ 2 := by rw [hyc']; nlinarith
    have hs := sin_le_sinSum h0 h2 4
    rw [show 2 * 4 + 1 = 9 from rfl] at hs
    have hmono : sin x ≤ sin ((k + 1) * (piHi : ℝ) / 48) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by rw [hx]; nlinarith) (by nlinarith)
        (by rw [hx]; gcongr)
    rw [hyc'] at hs
    rw [Rth_mul_sin]
    simp only [hi]; push_cast
    calc 38880000 * sin x / π ≤ 38880000 * sin x / (piLo : ℝ) := by
          gcongr
      _ ≤ 38880000 * ((sinSum 9 ((k + 1) * piHi / 48) : ℚ) : ℝ) / (piLo : ℝ) := by
          gcongr
          linarith

/-- The exact-arithmetic comparisons: for every angle but the 4th (15°) and the last (90°), the
table entry lies within half a third of both brackets. -/
theorem table_checks : ∀ k < 23, k ≠ 3 →
    ((sineTable.getD k 0 : ℚ) - 1 / 2 < lo k ∧ hi k < (sineTable.getD k 0 : ℚ) + 1 / 2) := by
  decide +kernel

/-- The comparisons for `R sin 15°`: both rational brackets `lo 3` and `hi 3` lie strictly between
`entry + ½` and `entry + 1`, where the entry is `3203115` thirds (`sineTable_fifteen_low` combines
this with `entry_bounds` to place the true value there too). -/
theorem fifteen_checks : (3203115 : ℚ) + 1 / 2 < lo 3 ∧ hi 3 < 3203116 := by
  decide +kernel

/-! ### The headline theorems -/

/-- The last entry of the table, `R sin 90°`, is Mādhava's radius `3437′44″48‴`. -/
theorem sineTable_last_eq_radius : sineTable.getD 23 0 = radius := by decide

/-- Mādhava's radius `3437′44″48‴` is the nearest third of arc to the true radius `10800/π`
arcminutes `≈ 3437′44″48.37‴`. -/
theorem radius_nearest : |(radius : ℝ) - Rth| < 1 / 2 := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpi0 : 0 < π := Real.pi_pos
  have hr : (radius : ℝ) = 12375888 := by norm_num [radius]
  rw [hr, abs_sub_lt_iff]
  unfold Rth
  constructor
  · -- 12375888 - 1/2 < 3600 * (10800 / π)
    rw [show (3600 : ℝ) * (10800 / π) = 38880000 / π by ring]
    have : 38880000 / (piHi : ℝ) ≤ 38880000 / π := by gcongr
    have hq : (12375888 : ℝ) - 1 / 2 < 38880000 / (piHi : ℝ) := by
      norm_num [piHi]
    linarith
  · rw [show (3600 : ℝ) * (10800 / π) = 38880000 / π by ring]
    have : 38880000 / π ≤ 38880000 / (piLo : ℝ) := by
      have : (0 : ℝ) < piLo := by norm_num [piLo]
      gcongr
    have hq : 38880000 / (piLo : ℝ) < 1 / 2 + 12375888 := by
      norm_num [piLo]
    linarith

/-- **Mādhava's sine table is right to the nearest third of arc, except at 15°.**
For each of the 24 angles `θₖ = (k+1) · 3¾°` other than `15°` (`k = 3`), the table entry differs
from the true R-sine `R sin θₖ` (with `R = 10800/π` arcminutes) by less than half a third of arc:
it is the nearest third. -/
theorem sineTable_nearest : ∀ k < 24, k ≠ 3 →
    |(sineTable.getD k 0 : ℝ) - Rth * sin ((k + 1) * π / 48)| < 1 / 2 := by
  intro k hk h3
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · obtain ⟨hl, hh⟩ := table_checks k hk h3
    obtain ⟨bl, bh⟩ := entry_bounds k (by omega)
    have hl' := (Rat.cast_lt (K := ℝ)).mpr hl
    have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
    push_cast at hl' hh'
    rw [abs_sub_lt_iff]; constructor <;> linarith
  · -- the last entry: `sin 90° = 1`
    have : ((23 : ℕ) + 1 : ℝ) * π / 48 = π / 2 := by push_cast; ring
    rw [this, Real.sin_pi_div_two, mul_one, sineTable_last_eq_radius]
    exact radius_nearest

/-- **The one exception: `R sin 15°` is one third below the nearest value.** The table gives
`889′45″15‴` (`3203115` thirds), but the true value is `889′45″15.61‴`: it exceeds the entry by more
than half a third and less than a whole one, so the nearest third is `889′45″16‴`. -/
theorem sineTable_fifteen_low :
    1 / 2 < Rth * sin (π / 12) - sineTable.getD 3 0 ∧
      Rth * sin (π / 12) - sineTable.getD 3 0 < 1 := by
  obtain ⟨hl, hh⟩ := fifteen_checks
  obtain ⟨bl, bh⟩ := entry_bounds 3 (by norm_num)
  have e : ((3 : ℕ) + 1 : ℝ) * π / 48 = π / 12 := by push_cast; ring
  rw [e] at bl bh
  have hl' := (Rat.cast_lt (K := ℝ)).mpr hl
  have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hl' hh'
  have h3 : (sineTable.getD 3 0 : ℝ) = 3203115 := by
    have : sineTable.getD 3 0 = 3203115 := by decide
    rw [this]; norm_num
  rw [h3]; constructor <;> linarith

/-- The nearest third to `R sin 15°` is `889′45″16‴`, one more than the table's entry. -/
theorem sineTable_fifteen_nearest :
    |((sineTable.getD 3 0 + 1 : ℕ) : ℝ) - Rth * sin (π / 12)| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := sineTable_fifteen_low
  push_cast
  rw [abs_sub_lt_iff]; constructor <;> linarith

end Yukti.Madhava
