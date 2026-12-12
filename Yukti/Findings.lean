import Yukti.Verses.SineTable
import Yukti.Verses.Chronograms
import Yukti.PiVerses
import Yukti.Madhava.SineTable
import Yukti.Madhava.Coefficients
import Yukti.Madhava.Series
import Yukti.Madhava.Correction
import Yukti.Yuktibhasa.Circle
import Yukti.Paramesvara
import Yukti.Yuktibhasa.Sine
import Yukti.Madhava.Sthaulya
import Yukti.Tantrasangraha.Arcsin
import Yukti.Chandas
import Yukti.Verses.Emend

/-!
# The findings, as theorems

The findings of the README and the website are restated here with their full statements, each
proved by the theorem that carries it. Several are other scholars' results, credited in the
docstrings; for those, what this library adds is the proof. Supporting details there, such as
the reading of single lines and words, the steps of the proofs, intermediate bounds, worked
examples, further series, the metre of further verses and other proposed emendations, are proved
in the files they cite and are not all repeated here.

Numbers about the sine are in *thirds of arc* (`1‴ = 1/3600′`); `Rth = 3600 · 10800/π` is the
radius of Mādhava's circle in thirds, so `Rth · sin θ` is the true R-sine of `θ`.
-/

namespace Yukti.Findings

open Real Filter Topology Finset Nat
open Yukti.Madhava Yukti.Yuktibhasa Yukti.Verses Yukti.PiVerses Yukti.Katapayadi

/-! ## 1. Jyeṣṭhadeva's proof of the series for π/4 holds -/

/-- Following the outline of the *Yuktibhāṣā*'s argument (c. 1530): dividing the side of the
square, the hypotenuses, the small arcs, the sums of powers, `1 − 1/3 + 1/5 − ⋯` tends to `π/4`.
Two steps are proved by modern routes rather than the text's: the small arcs by the sine
subtraction formula (the text uses similar triangles), the sums of powers by telescoping (the text
builds each sum from the one below).
Proved without Mathlib's own proof of this series (`tools/Depends.lean` checks that). The arc
is taken as Mathlib's `arctan`, with `arctan x ≤ x` and `sin x ≤ x`, which Mathlib proves by
calculus and Jyeṣṭhadeva by similar triangles. -/
theorem jyesthadeva_series :
    Tendsto (fun m : ℕ => ∑ k ∈ range m, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) atTop (𝓝 (π / 4)) :=
  madhava_leibniz_jyesthadeva

/-- And it gives more than convergence: after `m` terms the error has the sign of the next
term and is no larger than it. -/
theorem jyesthadeva_remainder (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ∧
      (-1 : ℝ) ^ m * (π / 4 - madhavaSum m) ≤ 1 / (2 * (m : ℝ) + 1) :=
  madhava_remainder m

/-- *Yuktibhāṣā* §6.3.2: the text replaces the product of two neighbouring hypotenuses by half the
sum of their squares, and then division by that half-sum by division by each square separately,
adding the results and halving. The true sum of the Rsines lies between the two versions, which
differ by at most `1/n²`; the second is the trapezoid rule. -/
theorem yuktibhasa_632 (n : ℕ) (hn : 1 ≤ n) :
    halfSumSqSum n ≤ jyardhaSum n ∧ jyardhaSum n ≤ avgQuotSum n ∧
      avgQuotSum n - halfSumSqSum n ≤ 1 / (n : ℝ) ^ 2 ∧
      avgQuotSum n = (lowerSum n + upperSum n) / 2 :=
  ⟨(yb632_bracket n).1, (yb632_bracket n).2, (yb632_close hn).2, avgQuotSum_eq n⟩

/-- The *saṅkalita* behind the π series: for `n ≥ 1`, `(1ᵏ + 2ᵏ + ⋯ + nᵏ) / nᵏ⁺¹` lies between
`1/(k+1)` and `1/(k+1) + 1/n`, so it tends to `1/(k+1)`. The limit is the text's; the bound and
its telescoping proof are modern, not the text's recursion on the power. -/
theorem sankalita_limit (k : ℕ) :
    (∀ n : ℕ, 1 ≤ n → 1 / ((k : ℝ) + 1) ≤ sankalita k n / (n : ℝ) ^ (k + 1) ∧
        sankalita k n / (n : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) + 1 / n) ∧
      Tendsto (fun n : ℕ => sankalita k n / (n : ℝ) ^ (k + 1)) atTop (𝓝 (1 / ((k : ℝ) + 1))) :=
  ⟨fun _ hn => sankalita_div_bounds k hn, tendsto_sankalita k⟩

/-- The *Yuktibhāṣā*'s route to the sine series, chapter 7: the second differences of the sines
are proportional to the sines… -/
theorem sine_second_difference (x h : ℝ) :
    sin (x + h) - 2 * sin x + sin (x - h) = -chordSq h * sin x :=
  second_difference x h

/-- …so summing the second differences twice gives the sine of `N` pieces through the sines of
the smaller ones, exactly… -/
theorem sine_repeated_summation (h : ℝ) (N : ℕ) :
    sin (N * h) = N * sin h - chordSq h * ∑ k ∈ range N, ((N : ℝ) - k) * sin (k * h) :=
  repeated_summation h N

/-- …and feeding the approximations back in, again and again, gives Mādhava's series
`sin s = s − s³/3! + s⁵/5! − ⋯`, proved without Mathlib's own proof of it or its Taylor bounds
(`tools/Depends.lean` checks that). Two helper facts, `sin x ≤ x` and `n·sin(s/n) → s`, do use the
derivative of the sine, which Mathlib proves from the exponential series that defines `sin`; so
the proof avoids Mathlib's sine series, not power series altogether. -/
theorem sine_series_yuktibhasa (s : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * s ^ (2 * n + 1) / ↑(2 * n + 1)!) (sin s) :=
  madhava_sine_yuktibhasa s

/-- For every real `u` and `m ≥ 1`, after `m` terms the error is at most the size of the next
term: `|sin u − Tₘ(u)| ≤ |u|²ᵐ⁺¹/(2m+1)!`. -/
theorem sine_series_error (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    |sin u - sinePartial m u| ≤ |u| ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) :=
  sine_error_abs m hm u

/-! ## 2. Mādhava's end corrections: exact error terms -/

/-- The partial sums `S n` that the corrections correct (`Yukti.Madhava.Correction`) are the
partial sums `madhavaSum n` of Jyeṣṭhadeva's proof (`Yukti.Yuktibhasa.Circle`): the two files
define the same sum. -/
theorem corrected_sums_are_jyesthadevas (n : ℕ) : S n = madhavaSum n := rfl

/-- With `n` terms and Mādhava's first or second correction, `1/(4n)` or `n/(4n² + 1)`, the error
in `π/4` is at most `1/(4n(n+1)(2n+1))` or `4/((2n+1)(4n²+1)(4n²+8n+5))`, which shrink like
`1/n³` and `1/n⁵`. These bounds, and the next, are already in the literature (Wikipedia,
*Madhava's correction term*, citing Sarma et al., *Gaṇita-Yukti-Bhāṣā*, 2008, vol. I,
pp. 201–207); what is added here is the proof. -/
theorem first_and_second_corrections (n : ℕ) (hn : 1 ≤ n) :
    |π / 4 - (S n + (-1) ^ n * F1 n)| ≤ 1 / (4 * (n : ℝ) * (n + 1) * (2 * n + 1)) ∧
      |π / 4 - (S n + (-1) ^ n * F2 n)| ≤
        4 / ((2 * (n : ℝ) + 1) * (4 * n ^ 2 + 1) * (4 * n ^ 2 + 8 * n + 5)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : |δ1 n| = 1 / (4 * (n : ℝ) * (n + 1) * (2 * n + 1)) := by
    rw [δ1, neg_div, abs_neg, abs_of_pos (by positivity)]
  have e2 : |δ2 n| = 4 / ((2 * (n : ℝ) + 1) * (4 * n ^ 2 + 1) * (4 * n ^ 2 + 8 * n + 5)) := by
    rw [δ2, abs_of_pos (by positivity)]
  exact ⟨e1 ▸ madhava_F1 hn, e2 ▸ madhava_F2 hn⟩

/-- With `n` terms and the third correction `(n² + 1)/(4n³ + 5n)`, the error in `π/4` is at
most `9/(n(n+1)(2n+1)(4n²+5)(4n²+8n+9))`, which shrinks like `1/n⁷` (a bound already in the
literature, as for `first_and_second_corrections`). -/
theorem third_correction (n : ℕ) (hn : 1 ≤ n) :
    |π / 4 - (S n + (-1) ^ n * F3 n)| ≤
      9 / ((n : ℝ) * (n + 1) * (2 * n + 1) * (4 * n ^ 2 + 5) * (4 * n ^ 2 + 8 * n + 9)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : |δ3 n| =
      9 / ((n : ℝ) * (n + 1) * (2 * n + 1) * (4 * n ^ 2 + 5) * (4 * n ^ 2 + 8 * n + 9)) := by
    rw [δ3, neg_div, abs_neg, abs_of_pos (by positivity)]
  exact e ▸ madhava_F3 hn

/-- Fifty terms and the third correction pin π to within `1.35 × 10⁻¹²`. -/
theorem fifty_terms_pi : |π - 4 * (S 50 + F3 50)| < 135 / 10 ^ 14 := fifty_terms

/-- Forty terms and the third correction, with the final fraction dropped, give the circumference
in Mādhava's verse, `2827433388233` for diameter `9 × 10¹¹`. This is one cell of a search, not an
explanation: as the number of terms grows the computed value passes through …233 (Krishnachandran,
arXiv:2405.11144, Table 3, finds it at 38 to 46 terms depending on how fractions are handled; his
forty-term entry is in the column headed "final rounding", whose entries are in fact integer
parts, as here), and he concludes the series does not account for Mādhava's number. -/
theorem forty_terms_give_madhavas_number : ⌊circumference40⌋ = 2827433388233 :=
  forty_terms_floor

/-- Krishnachandran's second error estimate (arXiv:2405.11134, §7.1, citing Calabrese, 1962): the
error after the third correction is more than half the defect `|δ3 n|` (the bound in
`third_correction`), and at the next step less than half of it. As an upper bound this is tighter
than `third_correction` only from eleven terms on; for fewer terms it is weaker
(`half_bounds_tighter`). -/
theorem third_correction_half (n : ℕ) (hn : 1 ≤ n) :
    |δ3 n| / 2 < |π / 4 - (S n + (-1) ^ n * F3 n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F3 (n + 1))| < |δ3 n| / 2 :=
  half_bounds_F3 hn

/-- When the half-sthaulya bounds beat the older ones: `½|δ(n)| < |δ(n+1)|` holds exactly from
`n = 4, 7, 10` on for the first, second and third corrections, and the reverse before. With `n + 1`
terms the half-sthaulya upper bound `½|δ(n)|` is then below the older `|δ(n+1)|`, and with `n`
terms the lower bound `½|δ(n)|` is above the older `|δ(n)| − |δ(n+1)|`: so the upper bounds are
the tighter from 5, 8 and 11 terms on, the lower bounds from 4, 7 and 10. -/
theorem half_bounds_tighter :
    ((∀ n : ℕ, 4 ≤ n → |δ1 n| / 2 < |δ1 (n + 1)|) ∧
        ∀ n : ℕ, 1 ≤ n → n < 4 → |δ1 (n + 1)| < |δ1 n| / 2) ∧
      ((∀ n : ℕ, 7 ≤ n → |δ2 n| / 2 < |δ2 (n + 1)|) ∧
        ∀ n : ℕ, 1 ≤ n → n < 7 → |δ2 (n + 1)| < |δ2 n| / 2) ∧
      ((∀ n : ℕ, 10 ≤ n → |δ3 n| / 2 < |δ3 (n + 1)|) ∧
        ∀ n : ℕ, 1 ≤ n → n < 10 → |δ3 (n + 1)| < |δ3 n| / 2) :=
  ⟨half_bound_crossover_F1, half_bound_crossover_F2, half_bound_crossover_F3⟩

/-- Mādhava's three corrections are the first three convergents of the continued fraction
`1/(4n + 2²/(4n + 4²/(4n + ⋯)))` (the expansion as cited in Krishnachandran, arXiv:2405.11134,
§7.2, from Rajagopal and Rangachari 1978 and Dutka 1982). What is proved is that each correction
equals the finite fraction cut after one, two or three levels; the infinite expansion of the
remainder is not proved here. -/
theorem corrections_are_convergents (n : ℕ) (hn : 1 ≤ n) :
    F1 n = K 1 (4 * n) ∧ F2 n = K 2 (4 * n) ∧ F3 n = K 3 (4 * n) :=
  ⟨F1_eq_K n, F2_eq_K hn, F3_eq_K hn⟩

/-- Krishnachandran's own fourth and fifth corrections are the next two convergents; with the
fifth, twenty terms pin π to within `1.02 × 10⁻¹³`. -/
theorem fifth_correction_twenty_terms :
    (∀ n : ℕ, 1 ≤ n → F4 n = K 4 (4 * n) ∧ F5 n = K 5 (4 * n)) ∧
      |π - 4 * (S 20 + F5 20)| < 102 / 10 ^ 15 :=
  ⟨fun _ hn => ⟨F4_eq_K hn, F5_eq_K hn⟩, twenty_terms_F5⟩

/-- The fifth-power series of the *Yuktidīpikā* (ch. II, vv. 287–288):
`π/4 = 4/(1⁵+4·1) − 4/(3⁵+4·3) + 4/(5⁵+4·5) − ⋯`. -/
theorem fifth_power_series :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (4 / ((2 * k + 1) ^ 5 + 4 * (2 * k + 1)))) (π / 4) :=
  series_fifth_power

/-- Three more series from the texts: verse 292 of the *Yuktidīpikā* (ch. II),
`π/4 = 1/2 + 1/(2²−1) − 1/(4²−1) + 1/(6²−1) − ⋯`, and the two series for `π/8` the
*Yuktibhāṣā* quotes, `π/8 = 1/(2²−1) + 1/(6²−1) + ⋯` and `π/8 = 1/2 − 1/(4²−1) − 1/(8²−1) − ⋯`.
The last two are not faster than `1 − 1/3 + 1/5 − ⋯`: their partial sums are `S(2N)/2` and
`(1 − S(2N+1))/2`, its own partial sums taken in pairs. -/
theorem verse_292_and_pi_eighths :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 2) ^ 2 - 1)) (π / 4 - 1 / 2) ∧
      HasSum (fun k : ℕ => 1 / ((4 * (k : ℝ) + 2) ^ 2 - 1)) (π / 8) ∧
      HasSum (fun k : ℕ => 1 / ((4 * (k : ℝ) + 4) ^ 2 - 1)) (1 / 2 - π / 8) ∧
      ∀ N : ℕ, S (2 * N) = 2 * ∑ k ∈ range N, 1 / ((4 * (k : ℝ) + 2) ^ 2 - 1) ∧
        S (2 * N + 1) = 1 - 2 * ∑ k ∈ range N, 1 / ((4 * (k : ℝ) + 4) ^ 2 - 1) :=
  ⟨series_verse_292, series_pi_div_eight_odd, series_pi_div_eight_even,
    fun N => ⟨S_pairs N, S_pairs' N⟩⟩

/-! ## 3. Three values of π in verse -/

/-- The number-words of Mādhava's verse (*vibudha, netra, gaja, ahi, …, bāhu*), separated by
hand and given as stems as in Krishnachandran (arXiv:2405.11144), read leftward give
`2827433388233`. -/
theorem madhava_verse_reads : Bhutasankhya.read madhavaPiWords = some 2827433388233 :=
  madhava_words

/-- His ratio is π to eleven decimal places, rounded: it is within `3 × 10⁻¹²` of π, and both
round to `3.14159265359`… -/
theorem madhava_ratio :
    |(2827433388233 : ℝ) / (9 * 10 ^ 11) - π| < 3 / 10 ^ 12 ∧
      round ((2827433388233 : ℝ) / (9 * 10 ^ 11) * 10 ^ 11) = 314159265359 ∧
      round (π * 10 ^ 11) = 314159265359 :=
  ⟨madhava_ratio_close, madhava_eleven_places⟩

/-- …but his circumference is not the nearest whole number: that is `…231`, and his `…233` is
more than 2.1 and less than 2.2 units high (as Krishnachandran pointed out, arXiv:2405.11144). -/
theorem madhava_circumference :
    2827433388230.8 < 9 * 10 ^ 11 * π ∧ 9 * 10 ^ 11 * π < 2827433388230.9 ∧
      round (9 * 10 ^ 11 * π) = 2827433388231 ∧
      2.1 < 2827433388233 - 9 * 10 ^ 11 * π ∧ 2827433388233 - 9 * 10 ^ 11 * π < 2.2 := by
  obtain ⟨h1, h2, h3⟩ := madhava_circumference_high
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The *Karaṇapaddhati*'s two words, read by machine, give the diameter `10¹⁰` and the
circumference `31415926536`, which is the nearest whole number to `10¹⁰ π`. -/
theorem karanapaddhati_nearest :
    ofIAST karanaDiameter = some (10 ^ 10) ∧ ofIAST karanaCircumference = some 31415926536 ∧
      round ((10 : ℝ) ^ 10 * π) = 31415926536 :=
  ⟨karana_words.1, karana_words.2, karana_nearest⟩

/-- Śaṅkaravarman's *Sadratnamālā* (c. 1820) gives, for a diameter of one *parārdha* (`10¹⁷`,
named earlier in the verse and not read here), the circumference `314159265358979324`, the nearest
whole number: correct to the unit, eighteen digits. -/
theorem sankaravarman_exact :
    ofIAST sadratnaIAST = some 314159265358979324 ∧
      round ((10 : ℝ) ^ 17 * π) = 314159265358979324 :=
  ⟨sadratna_words.1, sadratna_nearest⟩

/-- And Śaṅkaravarman's number is exactly what Mādhava's `√12` series gives when every fraction
is dropped as it goes (as Krishnachandran found): the 17 added terms sum to `354623317218212158`,
the 16 subtracted to `40464051859232834`, every later term is zero, and the difference is his
number. -/
theorem sankaravarman_by_truncation :
    sankaraAdded = 354623317218212158 ∧ sankaraSubtracted = 40464051859232834 ∧
      sankaraAdded - sankaraSubtracted = 314159265358979324 ∧
      ∀ k, 33 ≤ k → sankaraTerm k = 0 :=
  ⟨sadratna_by_truncation.1, sadratna_by_truncation.2.1, sadratna_by_truncation.2.2,
    fun _ hk => sankaraTerm_eq_zero hk⟩

/-! ## 4. The sine table -/

/-- The 24 quarter-lines of *śreṣṭhaṃ nāma variṣṭhānāṃ …*, read by machine in romanisation, in
Devanagari and in Malayalam script, are the table. -/
theorem sine_verse_is_table :
    sineRowsIAST.map (fun s => (ofIAST s).map sexagesimal) = sineTable.map some ∧
      sineRowsDevanagari.map (fun s => (ofDevanagari s).map sexagesimal) = sineTable.map some ∧
      sineRowsMalayalam.map (fun s => (ofMalayalam s).map sexagesimal) = sineTable.map some := by
  refine ⟨sine_verse_gives_table, ?_, ?_⟩
  · have h := congrArg (List.map (Option.map sexagesimal)) sine_rows_devanagari
    simpa [List.map_map, Function.comp_def, ← sine_rows_are_table] using h
  · have h := congrArg (List.map (Option.map sexagesimal)) sine_rows_malayalam
    simpa [List.map_map, Function.comp_def, ← sine_rows_are_table] using h

/-- Twenty-three of the 24 R-sines are the true value to the nearest third of arc… -/
theorem sine_table_23_exact : ∀ k < 24, k ≠ 3 →
    |(sineTable.getD k 0 : ℝ) - Rth * sin ((k + 1) * π / 48)| < 1 / 2 :=
  sineTable_nearest

/-- …and the remaining one, R sin 15° (the fourth entry), is one third below the nearest value:
the true value exceeds it by more than `½‴` and less than `1‴`. That the table is correctly
rounded except here is already known (Wikipedia's *Madhava's sine table* notes it); what is added
is the proof of all 24 comparisons. -/
theorem sine_table_fifteen :
    1 / 2 < Rth * sin (π / 12) - sineTable.getD 3 0 ∧
      Rth * sin (π / 12) - sineTable.getD 3 0 < 1 :=
  sineTable_fifteen_low

/-- Of the ten digits `ḷa` (ള) could stand for, only 9 makes the two lines that contain it give the
numbers the source prints. Read with 9, they are the table's entries for 33¾° and 37½°, which are
the true R-sines to the nearest third (`sine_verse_is_table`, `sine_table_23_exact`). -/
theorem lla_nine (d : Fin 10) :
    (ofIASTWithLla d "mūlaṁ viśuddhaṁ nāḷasya" = some 19095435 ∧
      ofIASTWithLla d "gānēṣu viraḷā narāḥ" = some 20924603) ↔ (d : Nat) = 9 :=
  lla_is_nine d

/-! ## 5. The coefficient verses, against the exact radius -/

/-- Mādhava's two coefficient verses (*vidvāṃs tunnabalaḥ …* and *stenaḥ strīpiśunaḥ …*, as in
K. V. Sarma's edition, read from a transcription of its page images that we have not checked
against the print), read by machine, give the five sine and six cosine coefficients, smallest
first. Against the exact radius, nine of the eleven are the nearest third to `R(π/2)ʲ/j!`… -/
theorem coefficient_verses :
    sineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) = sineCoeffs.reverse.map some ∧
      cosineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) =
        cosineCoeffs.reverse.map some ∧
      (∀ i < 4, |(sineCoeffs.getD i 0 : ℝ) - coef (2 * i + 3)| < 1 / 2) ∧
      ∀ i < 6, i ≠ 1 → |(cosineCoeffs.getD i 0 : ℝ) - coef (2 * i + 2)| < 1 / 2 :=
  ⟨sine_coeff_verse, cosine_coeff_verse, sineCoeffs_nearest, cosineCoeffs_nearest⟩

/-- …and two are below it. The sine verse's first word, *vidvāṃs*, gives `44‴` for `j = 11`, but
`R(π/2)¹¹/11!` is between `44½‴` and `45‴`… -/
theorem vidvan_is_low : sineCoeffs.getD 4 0 = 44 ∧ 1 / 2 < coef 11 - 44 ∧ coef 11 - 44 < 1 :=
  vidvan_low

/-- …and the cosine verse's `872′3″5‴` is likewise below the nearest third with the exact
radius, though only just: `R(π/2)⁴/4!` is `872′3″5.514‴`, `0.014‴` past the rounding point. On
Mādhava's own radius it is the nearest third (`cosine_four_near_tie`). -/
theorem cosine_four_is_low :
    cosineCoeffs.getD 1 0 = 3139385 ∧ 1 / 2 < coef 4 - 3139385 ∧ coef 4 - 3139385 < 1 :=
  cosine_four_low

/-- The cosine verse's `872′3″5‴` is the nearest third in two other ways: with Mādhava's own
rounded radius `3437′44″48‴` in place of `10800/π`, and when computed from the verse's own previous
coefficient `4241′9″0‴`, multiplying by `(π/2)²` and dividing by `12`. -/
theorem cosine_four_near_tie :
    |(radius : ℝ) * (π / 2) ^ 4 / 24 - 3139385| < 1 / 2 ∧
      |(15268140 : ℝ) * (π / 2) ^ 2 / 12 - 3139385| < 1 / 2 :=
  ⟨c4_from_madhava_radius, c4_from_verse_c2⟩

/-- With exactly the verse's coefficients the rules return Mādhava's radius `3437′44″48‴` and `0`
at 90°, while with the nearest thirds (exact radius) each misses by one third. (That the sine rule
returns the radius was noted by A. K. Bag, *Indian Journal of History of Science* 11, 1976, p. 56.)
Whether that is why the verse has them is a reading, not a theorem: a slip near the rounding point
would also give `44‴`. `vidvan_tail_folded` is the same 90° condition with unrounded numbers, not a
separate test. -/
theorem quadrant_exact :
    sineRule 5400 = (radius : ℚ) / 3600 ∧ cosineRule 5400 = 0 ∧
      (∀ i < 5, |(sineCoeffsNearest.getD i 0 : ℝ) - coef (2 * i + 3)| < 1 / 2) ∧
      (∀ i < 6, |(cosineCoeffsNearest.getD i 0 : ℝ) - coef (2 * i + 2)| < 1 / 2) ∧
      sineRuleWith sineCoeffsNearest 5400 = (radius : ℚ) / 3600 - 1 / 3600 ∧
      cosineRuleWith cosineCoeffsNearest 5400 = 1 / 3600 :=
  ⟨sineRule_quadrant, cosineRule_quadrant, sineCoeffsNearest_nearest, cosineCoeffsNearest_nearest,
    sineRule_nearest_quadrant, cosineRule_nearest_quadrant⟩

/-- `44‴` is also what one gets by folding the series' first two neglected terms into the last
coefficient at 90°: `R(π/2)¹¹/11! − R(π/2)¹³/13! + R(π/2)¹⁵/15!` is within half a third of `44`.
At 90° the rule is an alternating sum of its coefficients, so this is the condition "exact at 90°"
worked with unrounded numbers: it agrees with `quadrant_exact` and is not a further explanation of
the verse's value. -/
theorem vidvan_tail_folded : |coef 11 - coef 13 + coef 15 - 44| < 1 / 2 :=
  tail_folded

/-- Mādhava's sine rule is within three thirds of the true sine for every arc in the quadrant.
This is the bound the proof gives, not a sharp one: computed numerically (not proved), the error
never exceeds about `0.37‴`, reached at 90°. -/
theorem sine_rule_accurate (s : ℚ) (h0 : 0 ≤ s) (h1 : s ≤ 5400) :
    |((sineRule s : ℚ) : ℝ) - (10800 / π) * sin (s * π / 10800)| < 3 / 3600 :=
  sineRule_accurate s h0 h1

/-! ## 6. Twenty-one terms is not quite enough; two more series -/

/-- Twenty-one terms of the `√12` series miss π by between `5.8` and `5.9 × 10⁻¹²`, just over
half a unit in the eleventh decimal, so they round to `3.14159265360`; twenty-two round to
π's `3.14159265359`. -/
theorem sqrt12_twentyone :
    58 / 10 ^ 13 < sqrt12Sum 21 - π ∧ sqrt12Sum 21 - π < 59 / 10 ^ 13 ∧
      round (sqrt12Sum 21 * 10 ^ 11) = 314159265360 ∧
      round (sqrt12Sum 22 * 10 ^ 11) = 314159265359 :=
  ⟨sqrt12_err21.1, sqrt12_err21.2, sqrt12_round21, sqrt12_round22⟩

/-- The series usually called Nīlakaṇṭha's: `π = 3 + 4/(2·3·4) − 4/(4·5·6) + 4/(6·7·8) − ⋯`.
Since `(2k+2)(2k+3)(2k+4) = (2k+3)³ − (2k+3)`, it is the series of *Yuktidīpikā* ch. II, v. 290
(`series_cube`), which divides four times the diameter by the odd cubes less their roots. -/
theorem nilakantha_series : π = 3 + ∑' k, nilakanthaTerm k := nilakantha

/-- Mādhava's arctangent in his own terms: for an arc `θ` of less than `45°` on a circle of radius
`R ≠ 0`, the arc `Rθ` as a series in its sine `R sin θ` and cosine `R cos θ`. This is Mathlib's
arctangent series, rewritten; the *Yuktibhāṣā*'s derivation of it is not formalised. -/
theorem arc_from_sine_and_cosine {R θ : ℝ} (hR : R ≠ 0) (hθ : |θ| < π / 4) :
    HasSum (fun k : ℕ => (-1) ^ k * (R * (R * sin θ) ^ (2 * k + 1) /
      ((2 * k + 1) * (R * cos θ) ^ (2 * k + 1)))) (R * θ) :=
  madhava_arc hR hθ

/-! ## 7. Parameśvara's rule -/

/-- For any four points on a circle of radius `R`, taken in order, with sides `a, b, c, d` and
half-perimeter `s`: `16 R² (s−a)(s−b)(s−c)(s−d) = (ab+cd)(ac+bd)(ad+bc)`. -/
theorem paramesvara_rule (Q : Paramesvara.CyclicQuad) :
    16 * Q.R ^ 2 * ((Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d)) =
      (Q.a * Q.b + Q.c * Q.d) * (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) :=
  Q.paramesvara

/-- So the radius is `¼ √((ab+cd)(ac+bd)(ad+bc) / ((s−a)(s−b)(s−c)(s−d)))`. -/
theorem paramesvara_radius_formula (Q : Paramesvara.CyclicQuad) :
    Q.R = (1 / 4) * √((Q.a * Q.b + Q.c * Q.d) * (Q.a * Q.c + Q.b * Q.d) *
      (Q.a * Q.d + Q.b * Q.c) / ((Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d))) :=
  Q.paramesvara_radius

/-- Proved alongside it, in the same setting, the classical facts the rule is usually derived
from: Brahmagupta's area (shoelace area squared is `(s−a)(s−b)(s−c)(s−d)`), Ptolemy's theorem, and
the rule for each diagonal from the four sides. Here the rule itself is proved from the half-arc
sines and Brahmagupta's area; Ptolemy's theorem and the diagonal rules are not used in it. -/
theorem paramesvara_foundations (Q : Paramesvara.CyclicQuad) :
    Q.K ^ 2 = (Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d) ∧
      Q.p * Q.q = Q.a * Q.c + Q.b * Q.d ∧
      Q.p ^ 2 * (Q.a * Q.b + Q.c * Q.d) = (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) ∧
      Q.q ^ 2 * (Q.a * Q.d + Q.b * Q.c) = (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.b + Q.c * Q.d) :=
  ⟨Q.brahmagupta, Q.ptolemy, Q.diagonal_p, Q.diagonal_q⟩

/-! ## 8. Arcsine in the *Tantrasaṅgraha* (Krishnachandran, arXiv:2411.08296v1) -/

/-- Read by machine, the *Laghuvivṛti*'s lookup-table verse encodes values one second higher than
the table printed in Ramasubramanian and Sriram's edition (2011, Table 2.2) and reproduced by
Krishnachandran, in exactly three entries (k = 7, 18, 23). Those three words are exactly the ones
that begin with *dh*, which kaṭapayādi counts as 9 and which there gives the units of the seconds;
the printed values have 8 there. Inside *savadhūṭīndro* (k = 9) and *mamāśādhātrī* (k = 22) *dh*
also stands, and there the printed values agree with the verse, that is, with 9. -/
theorem arcsin_table_three_readings :
    arcsinRows.map ofIAST = Arcsin.verseValues.map some ∧
      (List.range 24).filter (fun i => Arcsin.verseValues.getD i 0 != arcsinPrinted.getD i 0) =
        [6, 17, 22] ∧
      (∀ i ∈ [6, 17, 22], Arcsin.verseValues.getD i 0 = arcsinPrinted.getD i 0 + 1) ∧
      (List.range 24).filter (fun i =>
          (Script.iast (arcsinRows.getD i "")).bind List.head? = some (Tok.cons .dh)) =
        [6, 17, 22] ∧
      (List.range 24).filter (fun i =>
          Tok.cons .dh ∈ (Script.iast (arcsinRows.getD i "")).getD []) = [6, 8, 17, 21, 22] ∧
      ∀ i ∈ [8, 21], Arcsin.verseValues.getD i 0 = arcsinPrinted.getD i 0 :=
  ⟨Arcsin.table_verse_iast, Arcsin.printed_differs.1, Arcsin.printed_differs.2,
    Arcsin.dh_positions⟩

/-- The division of the verse's last words is ours: read as the paper prints them,
*dhūpo'gnīnā* | *mbutilavanagaḥ* give 19 and 304363, which cannot be entries of this table;
divided one syllable later, *dhūpo'gnīnāmbu* | *tilavanagaḥ*, they give 300′19″ and 304′36″. -/
theorem arcsin_word_division :
    ofIAST "dhūpo'gnīnā" = some 19 ∧ ofIAST "mbutilavanagaḥ" = some 304363 ∧
      ofIAST "dhūpo'gnīnāmbu" = some 30019 ∧ ofIAST "tilavanagaḥ" = some 30436 :=
  Arcsin.word_division

/-- For 21 of the 24 entries, the verse gives, to the nearest second, the sine of the arc that
exceeds its sine by `k` seconds (stated for that arc `s`). -/
theorem arcsin_table_nearest (i : ℕ) (hi : i ∈ Arcsin.goodIdx) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 6000) (hs : Arcsin.h s = ((i + 1 : ℕ) : ℝ) / 60) :
    |(s - ((i + 1 : ℕ) : ℝ) / 60) - (Arcsin.mins (Arcsin.verseValues.getD i 0) : ℝ)| < 1 / 120 :=
  Arcsin.table_nearest i hi hs0 hs1 hs

/-- The cube-root rule offered as the table's rationale, at `k = 24`: the cube root `mc` of
`24R²/10` is within `3″` below the exact arc `s`, but more than `20″` above the exact sine
`s − 24″`. So it gives the arc, not the sine. -/
theorem arcsin_cubic_rule {mc s : ℝ} (hmc : 0 ≤ mc) (hcube : mc ^ 3 = 24 * Arcsin.R ^ 2 / 10)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : Arcsin.h s = 24 / 60) :
    (s - 3 / 60 < mc ∧ mc < s) ∧ (s - 24 / 60) + 1 / 3 < mc :=
  ⟨Arcsin.cubic_is_arc hmc hcube hs0 hs1 hs, Arcsin.cubic_rule_off hmc hcube hs0 hs1 hs⟩

/-- Śaṅkara Vāriyar's iteration for the arc, computed to eight coefficients: the `i`-th iterate
has the first `i + 1` of them right, and from the seventh iterate on all eight are the ternary-tree
numbers 1, 1, 3, 12, 55, 273, 1428, 7752, that is `(3j)!/(j!(2j+1)!)` (OEIS A001764), the division
being exact. (Krishnachandran found the sequence, arXiv:2411.08296, §5.3; Lean recomputes it.) -/
theorem variyar_iteration_coefficients :
    Arcsin.a001764List = [1, 1, 3, 12, 55, 273, 1428, 7752] ∧
      (∀ j < 8, Arcsin.a001764List.getD j 0 =
        (3 * j).factorial / (j.factorial * (2 * j + 1).factorial)) ∧
      (∀ j < 8, Arcsin.a001764List.getD j 0 * (j.factorial * (2 * j + 1).factorial) =
        (3 * j).factorial) ∧
      (∀ i ≤ 8, (Arcsin.g i).take (i + 1) = Arcsin.a001764List.take (i + 1)) ∧
      ∀ i, 7 ≤ i → Arcsin.g i = Arcsin.a001764List :=
  ⟨rfl, Arcsin.a001764, Arcsin.a001764_exact, Arcsin.variyar_coefficients.1, Arcsin.g_settled⟩

/-- The closed form `(2/√(3t)) sin(⅓ arcsin(3√(3t) x/2))`, which Krishnachandran quotes (§5.3)
from T. Copeland's note of 2012 (it is the classical trigonometric root of a cubic), is a root of
`s = x + t s³`, the equation Vāriyar's iteration iterates. That the iterates converge to it is not
proved. -/
theorem variyar_closed_form_root {t x : ℝ} (ht : 0 < t) (hy : |3 * √(3 * t) * x / 2| ≤ 1) :
    2 / √(3 * t) * sin (arcsin (3 * √(3 * t) * x / 2) / 3) =
      x + t * (2 / √(3 * t) * sin (arcsin (3 * √(3 * t) * x / 2) / 3)) ^ 3 :=
  Arcsin.variyar_closed_form ht hy

/-- Nīlakaṇṭha's small-arc rule (*Tantrasaṅgraha* 2.17): `R sin(s/R) = s − s³/(6R²)` within
`s⁵/(120R⁴)`, for every radius `R > 0` and arc `s ≥ 0`. -/
theorem nilakantha_small_arc {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    |R * sin (s / R) - (s - s ^ 3 / (6 * R ^ 2))| ≤ s ^ 5 / (120 * R ^ 4) :=
  Arcsin.small_arc_rule hR hs

/-- The same rule run backwards (*Tantrasaṅgraha* 2.37, as Śaṅkara Vāriyar explains it; the first
step of his iteration): on the unit circle, `arcsin x = x + x³/6` within `x⁵/9` for `0 ≤ x ≤ ½`. -/
theorem nilakantha_small_arc_inverse {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |arcsin x - (x + x ^ 3 / 6)| ≤ x ^ 5 / 9 :=
  Arcsin.inverse_small_arc hx0 hx

/-- Nīlakaṇṭha's rule for large sines (*Tantrasaṅgraha* 2.14) is exactly a tangent: twice the
radius divided by the *cheda* (the sum of the cosines over the difference of the sines) is
`2R tan((θ₂ − θ₁)/2)`. For a step of `225′` (`810000‴`) on Mādhava's radius `3437′44″48‴` (twice
it is `24751776‴`), the rule's excess over the step is between 289 and 289½ thirds, so `4″49‴` as
Krishnachandran gives it. -/
theorem large_arc_rule (R θ₁ θ₂ : ℝ) (h : cos θ₂ + cos θ₁ ≠ 0) :
    2 * R / ((cos θ₂ + cos θ₁) / (sin θ₂ - sin θ₁)) = 2 * R * tan ((θ₂ - θ₁) / 2) ∧
      289 < 24751776 * tan ((810000 / 24751776 : ℚ) : ℝ) - 810000 ∧
      24751776 * tan ((810000 / 24751776 : ℚ) : ℝ) - 810000 < 289 + 1 / 2 :=
  ⟨Arcsin.large_arc_identity R θ₁ θ₂ h, Arcsin.large_arc_error⟩

/-- The rule for large sines on Krishnachandran's worked example, the arc of the sine `3000′` from
Mādhava's table: the computed arc `3646′11″14‴` has a sine within one third of `3000′`. The true
arc lies between `3646′11″12‴` and `3646′11″13‴` (the first has a sine below `3000′`, the second
one above), so the computed arc is between one and two thirds too long. -/
theorem large_arc_rule_example :
    |Rth * sin (13126274 * π / 38880000) - 10800000| < 1 ∧
      Rth * sin (13126272 * π / 38880000) < 10800000 ∧
      10800000 < Rth * sin (13126273 * π / 38880000) :=
  ⟨Arcsin.large_arc_example_accurate, Arcsin.large_arc_example_arc⟩

/-- Krishnachandran's paper also works the *Yuktibhāṣā*'s circumference, in an example it
attributes to Rāmavarma (Maru) Tampurān (§8.2, Figure 4): a diameter of `1400′`, starting from
`22/7`. The true circumference is `4398′13″47‴` to the nearest third; the computation as printed
ends at `4398′14″24‴`, 37 thirds high. By the figure's own intermediate values its correction `Δ`
should be `26″34‴`, not the `26″24‴` written there (the further step to `Δ + Δ³/(6D²)` adds less
than a third), and with it the result would be `4398′13″44‴`. The printed result is exactly
`1400 × 3.1416`. -/
theorem tampuran_circumference :
    (round ((1400 * 3600 : ℝ) * π) = 15833627 ∧ 15833627 = 4398 * 3600 + 13 * 60 + 47 ∧
        4398 * 3600 + 14 * 60 + 24 = 15833627 + 37) ∧
      (700 * 3600 + 13 * 60 + 17) - (699 * 3600 + 46 * 60 + 43) = 26 * 60 + 34 ∧
      1594 ^ 3 < 6 * (1400 * 3600) ^ 2 ∧
      4400 * 3600 - 4 * (26 * 60 + 24) = 4398 * 3600 + 14 * 60 + 24 ∧
      4400 * 3600 - 4 * (26 * 60 + 34) = 4398 * 3600 + 13 * 60 + 44 ∧
      ((4398 * 3600 + 14 * 60 + 24 : ℕ) : ℚ) = 1400 * 3600 * (31416 / 10000) :=
  ⟨Arcsin.tampuran_example, Arcsin.tampuran_delta⟩

/-! ## 9. Metre, and corrections proposed rather than applied -/

/-- All 24 quarter-lines of Mādhava's sine table scan as *anuṣṭubh*: 21 in the regular form,
lines 9 and 11 as *ma-vipulā* and line 23 as *ra-vipulā*, each with its word break where the
variant needs it. The metre is an independent but partial check on the transcription: it tests
the number of syllables, the weights of the 5th to 7th syllables and two conditions on the 2nd to
4th (`Chandas.anuPada`), so most changes of vowel length in the first four syllables go unseen,
and it cannot see one consonant changed for another, or one vowel for another of the same
length. -/
theorem sine_table_meter :
    Chandas.sineForms =
        [some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
         some .pathya, some .pathya, some .ma, some .pathya, some .ma, some .pathya,
         some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
         some .pathya, some .pathya, some .pathya, some .pathya, some .ra, some .pathya] ∧
      ((Chandas.sineForms.zipIdx.filter fun (f, _) => f != some .pathya).map
        fun (_, k) => k + 1) = [9, 11, 23] :=
  ⟨Chandas.sine_table_scans, Chandas.sine_table_variants⟩

/-- The first quarters of both coefficient verses, as printed in K. V. Sarma's edition (read from
a transcription of its page images that we have not checked against the print), have the syllable
weights of *śārdūlavikrīḍita*, with a word break at its caesura after the 12th syllable; the bare
code words that Wikipedia lists are not verse and do not scan. The other quarters are not
tested. -/
theorem coefficient_verses_scan :
    (Prosody.scan vidvanPada).map (fun sc => Chandas.matchesAnceps Chandas.sardula sc.weights) =
        some true ∧
      (Prosody.scan stenaPada).map (fun sc => Chandas.matchesAnceps Chandas.sardula sc.weights) =
        some true ∧
      (Prosody.scan vidvanPada).map (fun sc => sc.wordEnds.contains 12) = some true ∧
      (Prosody.scan stenaPada).map (fun sc => sc.wordEnds.contains 12) = some true ∧
      (Prosody.scan Chandas.sineStems).map
          (fun sc => Chandas.mismatches Chandas.sardula sc.weights) = some [5, 11] :=
  ⟨Chandas.vidvan_scans, Chandas.stena_scans, Chandas.coefficient_verses_caesura.1,
    Chandas.coefficient_verses_caesura.2, Chandas.stems_are_not_verse.1⟩

/-- The line for R sin 15°, read as digits, can be made the nearest third (one more than the
table's entry) by changing exactly one digit: the first, 5 (*ma*), to 6. A syllable gives 6 when
its consonant, alone or last in a conjunct, is *c*, *t* or *ṣ*. Whether any such change makes a
word is a judgement, not a theorem. -/
theorem fifteen_single_change :
    (digitsOfIAST .last (sineRowsIAST.getD 3 "")).map (Emend.singleChanges · 8894516) =
        some [(0, 6)] ∧
      sexagesimal 8894516 = sineTable.getD 3 0 + 1 ∧
      Emend.withDigit 6 = [.c, .t, .ssa] := by
  obtain ⟨h1, h2, h3, h4, -⟩ := Emend.fifteen_emendation
  refine ⟨?_, by decide, h4⟩
  rw [h1, h2, Option.map_some, h3]

/-- The coefficient *vidvān*, `44‴`, would be "corrected" to its nearest value `45‴` by changing
one syllable, the first, to one whose consonant, alone or last in a conjunct, is worth 5 (*ṅ*,
*ṇ*, *m* or *ś*). But with `45` in place of `44`, the other coefficients as in the verse, Mādhava's
sine rule misses his radius at 90° by a third, while with `44` it gives it exactly. -/
theorem vidvan_emendation :
    ofIAST "vidvān" = some 44 ∧ digitsOfIAST .last "vidvān" = some [4, 4] ∧
      Emend.singleChanges [4, 4] 45 = [(0, 5)] ∧ Emend.withDigit 5 = [.nga, .nna, .m, .sha] ∧
      ["ṅidvān", "ṇidvān", "midvān", "śidvān"].map ofIAST =
        [some 45, some 45, some 45, some 45] ∧
      sineRule 5400 = (radius : ℚ) / 3600 ∧
      sineRuleWith sineCoeffsNearest 5400 = (radius : ℚ) / 3600 - 1 / 3600 :=
  Emend.vidvan_emendation_breaks_rule

/-- No change of a single word turns Mādhava's circumference into the nearest whole number
(for the words in our dictionary of word-numerals): a one-word copying slip does not explain the
two extra units. What Mādhava himself computed is not something this can show. -/
theorem madhava_no_single_word_fix (i : ℕ) (hi : i < 11) (w : String) :
    Bhutasankhya.read (madhavaPiWords.set i w) ≠ some 2827433388231 :=
  Emend.madhava_no_single_word i hi w

/-! ## 10. Script, calendar and rāga names -/

/-- Three Unicode encodings of the Malayalam line for 7½° read the same: `ra` with *candrakkala*
(as transliterated from the Devanagari), the *chillu* written with a zero-width joiner (text
before Unicode 5.1), and the single *chillu* character `ർ`. -/
theorem malayalam_spellings :
    ofMalayalam "ഹിമാദ്രിര്വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിര്‍വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിർവേദഭാവനഃ" = some 4484258 :=
  malayalam_chillu_spellings

/-- *āyurārogyasaukhyam*, the last words of the *Nārāyaṇīyam*, is Kali day 1 712 210:
28 November 1586 in the Julian calendar counting the first Kali day as day 0 (27 November counting
it as day 1, `Yukti.Verses.whish_date`). -/
theorem narayaniyam :
    ofIAST narayaniyamIAST = some 1712210 ∧ kaliToJulian 1712210 = (1586, 11, 28) :=
  ⟨narayaniyam_day.1, narayaniyam_date⟩

/-- The *melakarta* names, read by their first two syllables right to left, do not follow one
rule. *Cakravākam* 16, *Divyamaṇi* 48, *Viśvambharī* 54, *Śyāmalāṅgī* 55, *Citrāmbarī* 66 and
*Jyotisvarūpiṇī* 68 need the *first* consonant of a conjunct (the last gives 26, 18, 44, 51, 26,
61); *Sūryakāntam* 17 needs the last (the first gives 27); and *Siṃhendramadhyamam* reads 87 by
either rule, and 57 once its anusvāra is sounded as `m`: as *simha* by the first rule, or, respelt
*sihma* as Wikipedia's *Katapayadi system* suggests (after *brāhmaṇa*), by the last.
*Naṭabhairavī* 20 reads 10 by either rule (`melakarta_by_neither`). -/
theorem melakarta_names :
    [ "cakravākam", "divyamaṇi", "viśvambharī", "śyāmalāṅgī", "citrāmbarī",
        "jyotisvarūpiṇī"].map (melakarta .first) =
        [some 16, some 48, some 54, some 55, some 66, some 68] ∧
      [ "cakravākam", "divyamaṇi", "viśvambharī", "śyāmalāṅgī", "citrāmbarī",
        "jyotisvarūpiṇī"].map (melakarta .last) =
        [some 26, some 18, some 44, some 51, some 26, some 61] ∧
      melakarta .last "sūryakāntam" = some 17 ∧ melakarta .first "sūryakāntam" = some 27 ∧
      melakarta .last "siṃhendramadhyamam" = some 87 ∧
      melakarta .first "siṃhendramadhyamam" = some 87 ∧
      melakarta .first "simhendramadhyamam" = some 57 ∧
      melakarta .last "sihmendramadhyamam" = some 57 ∧
      melakarta .last "naṭabhairavī" = some 10 ∧ melakarta .first "naṭabhairavī" = some 10 := by
  obtain ⟨h1, h2⟩ := melakarta_first_consonant
  obtain ⟨h3, h4, -, -⟩ := melakarta_by_rule
  obtain ⟨-, -, -, h5, h6, -⟩ := melakarta_by_neither
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h3 h4
  exact ⟨h1, h2, h3.2.1, h4.2.1, simhendramadhyamam.1, simhendramadhyamam.2.1,
    simhendramadhyamam.2.2.1, simhendramadhyamam.2.2.2, h5, h6⟩

end Yukti.Findings
