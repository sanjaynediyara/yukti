import Mathlib.Analysis.Real.Pi.Bounds
import Yukti.Numerals.Katapayadi
import Yukti.Numerals.Bhutasankhya
import Yukti.Verses.Text

/-!
# Three values of π, in verse

| source | code | diameter | circumference | |
|---|---|---|---|---|
| Mādhava (*Kriyākramakarī*) | bhūtasaṅkhyā | 9 × 10¹¹ | 2 827 433 388 233 | 2 units high |
| *Karaṇapaddhati* | kaṭapayādi | 10¹⁰ | 31 415 926 536 | nearest |
| Śaṅkaravarman, *Sadratnamālā* (c. 1820) | kaṭapayādi | 10¹⁷ | 314 159 265 358 979 324 | nearest |

The two kaṭapayādi verses are read by machine from their text (`Yukti.Katapayadi`). Mādhava's
bhūtasaṅkhyā verse is read from its eleven number-words, split from the line and reduced to stems
by hand as in Krishnachandran's paper (`madhavaPiWords`, `Yukti.Bhutasankhya`). Each value is
compared with π using Mathlib's bounds `3.14159265358979323846 < π < 3.14159265358979323847`.

Mādhava's ratio is π to eleven decimal places. His circumference, though, is not the nearest
whole number to the true one: it is between 2.1 and 2.2 units too high. That was pointed out by
V. N. Krishnachandran (*On Śaṅkara Varman's (correct) and Mādhava's (incorrect) values for the
circumferences of circles*, arXiv:2405.11144, 2024); here it is checked. Śaṅkaravarman's
value, four centuries later, is the nearest whole number, to 18 digits.
-/

namespace Yukti.PiVerses

open Real Yukti.Verses

/-! ## Mādhava -/

/-- The verse's eleven number-words, split and reduced to stems by hand (`madhavaPiWords`), read
leftward, give `2827433388233`. -/
theorem madhava_words : Bhutasankhya.read madhavaPiWords = some 2827433388233 := by
  decide +kernel

/-- *nava nikharva*: nine (*nava*) *nikharva*, a *nikharva* being 10¹¹ in the *Līlāvatī*'s
scale. Both words are read from the dictionary. -/
theorem nava_nikharva :
    ((Bhutasankhya.value "nava").bind fun n => (Bhutasankhya.place "nikharva").map (n * ·)) =
      some (9 * 10 ^ 11) := by
  decide +kernel

/-- **Mādhava's π.** The circumference he gives, divided by the diameter, is within
`3 × 10⁻¹²` of π. -/
theorem madhava_ratio_close :
    |(2827433388233 : ℝ) / (9 * 10 ^ 11) - π| < 3 / 10 ^ 12 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  rw [abs_lt]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Rounded to eleven decimal places, Mādhava's ratio and π are the same number,
`3.14159265359`. -/
theorem madhava_eleven_places :
    round ((2827433388233 : ℝ) / (9 * 10 ^ 11) * 10 ^ 11) = 314159265359 ∧
      round (π * 10 ^ 11) = 314159265359 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · rw [round_eq, Int.floor_eq_iff]; norm_num
  · rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> nlinarith

/-- **Mādhava's circumference is two units high.** The true circumference of a circle of
diameter `9 × 10¹¹` lies between `2827433388230.8` and `2827433388230.9`; the nearest whole
number is `…231`, and Mādhava's `…233` is more than 2.1 and less than 2.2 too large. -/
theorem madhava_circumference_high :
    2827433388230.8 < 9 * 10 ^ 11 * π ∧ 9 * 10 ^ 11 * π < 2827433388230.9 ∧
      round (9 * 10 ^ 11 * π) = 2827433388231 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  refine ⟨by norm_num at h1 ⊢; linarith, by norm_num at h2 ⊢; linarith, ?_⟩
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> norm_num <;> linarith

/-! ## *Karaṇapaddhati* -/

/-- The diameter word `anūnanūnnānananunnanityai` is `10¹⁰` and the circumference word
`caṇḍāṃśucandrādhamakuṃbhipālair` is `31415926536`. -/
theorem karana_words :
    Katapayadi.ofIAST karanaDiameter = some (10 ^ 10) ∧
      Katapayadi.ofIAST karanaCircumference = some 31415926536 := by
  decide +kernel

/-- The same two words written in Malayalam script give the same numbers. -/
theorem karana_words_malayalam :
    karanaMalayalam.map Katapayadi.ofMalayalam = [some (10 ^ 10), some 31415926536] := by
  decide +kernel

/-- The *Karaṇapaddhati*'s circumference is the nearest whole number to `10¹⁰ π`. -/
theorem karana_nearest : round ((10 : ℝ) ^ 10 * π) = 31415926536 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> norm_num <;> linarith

/-! ## Śaṅkaravarman, *Sadratnamālā* -/

/-- *bhadrāmbudhisiddhajanmagaṇitaśraddhā sma yad bhūpagīḥ*, read in romanisation,
Devanagari or Malayalam script, is `314159265358979324`. -/
theorem sadratna_words :
    Katapayadi.ofIAST sadratnaIAST = some 314159265358979324 ∧
      Katapayadi.ofDevanagari sadratnaDevanagari = some 314159265358979324 ∧
      Katapayadi.ofMalayalam sadratnaMalayalam = some 314159265358979324 := by
  decide +kernel

/-- **Śaṅkaravarman's circumference is exact to the unit.** For a diameter of `10¹⁷`, the
*Sadratnamālā*'s `314159265358979324` is the nearest whole number to the true
circumference: π to seventeen decimal places, correctly rounded. -/
theorem sadratna_nearest : round ((10 : ℝ) ^ 17 * π) = 314159265358979324 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> norm_num <;> linarith

/-! ### How Śaṅkaravarman could have got it

V. N. Krishnachandran (arXiv:2405.11144, §5.1) shows that the *Sadratnamālā*'s number is what
Mādhava's `√12` series, `C = √(12 D²) (1 − 1/(3·3) + 1/(5·3²) − ⋯)`, gives for `D = 10¹⁷` when
"the fractional parts in the results of every operation" are ignored. Here that computation
is done exactly, in whole numbers. Dropping the fraction after dividing by `3` again and again,
then by the odd number, is the same as dropping it once after dividing by `3ᵏ (2k+1)`
(`sankaraTerm_stepwise`). -/

/-- `⌊√(12 · 10³⁴)⌋`, the starting number `√(12 D²)` with its fraction dropped. -/
def sankaraRoot : Nat := 346410161513775458

/-- `sankaraRoot` really is the whole part of `√(12 · 10³⁴)`. -/
theorem sankaraRoot_spec :
    sankaraRoot ^ 2 ≤ 12 * 10 ^ 34 ∧ 12 * 10 ^ 34 < (sankaraRoot + 1) ^ 2 := by decide

/-- The `k`-th term of the series, fraction dropped: `⌊√(12 D²) / (3ᵏ (2k+1))⌋`. -/
def sankaraTerm (k : Nat) : Nat := sankaraRoot / (3 ^ k * (2 * k + 1))

/-- The step-by-step version: `sankaraRoot` divided by `3`, `k` times, the fraction dropped each
time. -/
def sankaraThird : Nat → Nat
  | 0 => sankaraRoot
  | k + 1 => sankaraThird k / 3

/-- Dividing by `3` step by step, then by `2k + 1`, dropping the fraction at every step, gives
`sankaraTerm k`. -/
theorem sankaraTerm_stepwise (k : Nat) : sankaraThird k / (2 * k + 1) = sankaraTerm k := by
  have h : ∀ k, sankaraThird k = sankaraRoot / 3 ^ k := by
    intro k
    induction k with
    | zero => simp [sankaraThird]
    | succ k ih => rw [sankaraThird, ih, Nat.div_div_eq_div_mul, pow_succ]
  rw [h, Nat.div_div_eq_div_mul, sankaraTerm]

/-- From the 34th term on, every term is zero, so the computation stops by itself. -/
theorem sankaraTerm_eq_zero {k : Nat} (hk : 33 ≤ k) : sankaraTerm k = 0 := by
  unfold sankaraTerm
  apply Nat.div_eq_of_lt
  calc sankaraRoot < 3 ^ 33 * (2 * 33 + 1) := by decide
    _ ≤ 3 ^ k * (2 * k + 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) (by omega)

/-- The terms that are added (`k = 0, 2, 4, …`) and subtracted (`k = 1, 3, 5, …`). -/
def sankaraAdded : Nat := ((List.range 33).filter (· % 2 == 0)).map sankaraTerm |>.sum
/-- The terms that are subtracted. -/
def sankaraSubtracted : Nat := ((List.range 33).filter (· % 2 == 1)).map sankaraTerm |>.sum

/-- **The *Sadratnamālā*'s number, reproduced.** With every fraction dropped, the added terms
sum to `354623317218212158`, the subtracted ones to `40464051859232834`, and the difference is
`314159265358979324`, Śaṅkaravarman's circumference for diameter `10¹⁷`, to the last digit
(Krishnachandran's sums, checked). Since that number is also `10¹⁷ π` correctly rounded
(`sadratna_nearest`), any accurate enough method gives it: the match shows one way he could have
got it, not which way he did. -/
theorem sadratna_by_truncation :
    sankaraAdded = 354623317218212158 ∧ sankaraSubtracted = 40464051859232834 ∧
      sankaraAdded - sankaraSubtracted = 314159265358979324 := by
  decide +kernel

end Yukti.PiVerses
