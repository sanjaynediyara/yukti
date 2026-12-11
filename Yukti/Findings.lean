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
# What we found, as theorems

Every claim in the README and on the website is restated here, in full, and proved by the
theorem that carries it. If a sentence there has no line here, it is not a finding.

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
sum of their squares, and that by "divide by each square and halve". The true sum of the Rsines
lies between the two versions, which differ by at most `1/n²`; the second is the trapezoid rule. -/
theorem yuktibhasa_632 (n : ℕ) (hn : 1 ≤ n) :
    halfSumSqSum n ≤ jyardhaSum n ∧ jyardhaSum n ≤ avgQuotSum n ∧
      avgQuotSum n - halfSumSqSum n ≤ 1 / (n : ℝ) ^ 2 ∧
      avgQuotSum n = (lowerSum n + upperSum n) / 2 :=
  ⟨(yb632_bracket n).1, (yb632_bracket n).2, (yb632_close hn).2, avgQuotSum_eq n⟩

/-- The *saṅkalita* behind it: `(1ᵏ + 2ᵏ + ⋯ + nᵏ) / nᵏ⁺¹ → 1/(k+1)`. The result is the text's;
the proof here is a modern telescoping bound, not the text's recursion on the power. -/
theorem sankalita_limit (k : ℕ) :
    Tendsto (fun n : ℕ => sankalita k n / (n : ℝ) ^ (k + 1)) atTop (𝓝 (1 / ((k : ℝ) + 1))) :=
  tendsto_sankalita k

/-- The *Yuktibhāṣā*'s route to the sine series, chapter 7: the second differences of the sines
are proportional to the sines… -/
theorem sine_second_difference (x h : ℝ) :
    sin (x + h) - 2 * sin x + sin (x - h) = -chordSq h * sin x :=
  second_difference x h

/-- …so summing twice (*vāra-saṅkalita*) gives the sine of `N` pieces through the sines of
the smaller ones, exactly… -/
theorem sine_repeated_summation (h : ℝ) (N : ℕ) :
    sin (N * h) = N * sin h - chordSq h * ∑ k ∈ range N, ((N : ℝ) - k) * sin (k * h) :=
  repeated_summation h N

/-- …and feeding the approximations back in, again and again, gives Mādhava's series
`sin s = s − s³/3! + s⁵/5! − ⋯`, proved without Mathlib's own proof of it or its Taylor bounds
(`tools/Depends.lean` checks that). Two helper facts, `sin x ≤ x` and `n·sin(s/n) → s`, do use the
derivative of the sine. -/
theorem sine_series_yuktibhasa (s : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * s ^ (2 * n + 1) / ↑(2 * n + 1)!) (sin s) :=
  madhava_sine_yuktibhasa s

/-- After `m` terms the error is at most the next term: `|sin u − Tₘ(u)| ≤ u²ᵐ⁺¹/(2m+1)!`. -/
theorem sine_series_error (m : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    |sin u - sinePartial m u| ≤ u ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) :=
  sine_error m hm hu

/-! ## 2. Mādhava's end corrections: exact error terms -/

/-- With `n` terms and the third correction `(n² + 1)/(4n³ + 5n)`, the error in `π/4` is at
most `9/(n(n+1)(2n+1)(4n²+5)(4n²+8n+9))`, which shrinks like `1/n⁷`. -/
theorem third_correction (n : ℕ) (hn : 1 ≤ n) :
    |π / 4 - (S n + (-1) ^ n * F3 n)| ≤ |δ3 n| :=
  madhava_F3 hn

/-- Fifty terms and the third correction pin π to within `1.35 × 10⁻¹²`. -/
theorem fifty_terms_pi : |π - 4 * (S 50 + F3 50)| < 135 / 10 ^ 14 := fifty_terms

/-- Forty terms and the third correction, with the final fraction dropped, give the circumference
in Mādhava's verse, `2827433388233` for diameter `9 × 10¹¹`. This is one cell of a search, not an
explanation: as the number of terms grows the computed value passes through …233 (Krishnachandran,
arXiv:2405.11144, Table 3, finds it at 38 to 46 terms depending on how fractions are handled), and
he concludes the series does not account for Mādhava's number. -/
theorem forty_terms_give_madhavas_number : ⌊circumference40⌋ = 2827433388233 :=
  forty_terms_floor

/-- Krishnachandran's sharper bound (arXiv:2405.11134, §7.1): the error after the third
correction is more than half the defect, and at the next step less than half of it. -/
theorem third_correction_half (n : ℕ) (hn : 1 ≤ n) :
    |δ3 n| / 2 < |π / 4 - (S n + (-1) ^ n * F3 n)| ∧
      |π / 4 - (S (n + 1) + (-1) ^ (n + 1) * F3 (n + 1))| < |δ3 n| / 2 :=
  half_bounds_F3 hn

/-- Mādhava's corrections are the convergents of the continued fraction
`1/(4n + 2²/(4n + 4²/(4n + ⋯)))` (Krishnachandran §7.2). -/
theorem corrections_are_convergents (n : ℕ) (hn : 1 ≤ n) :
    F1 n = K 1 (4 * n) ∧ F2 n = K 2 (4 * n) ∧ F3 n = K 3 (4 * n) :=
  ⟨F1_eq_K n, F2_eq_K hn, F3_eq_K hn⟩

/-- Taking the fifth convergent (Krishnachandran's own extension), twenty terms pin π to within
`1.02 × 10⁻¹³`. -/
theorem fifth_correction_twenty_terms : |π - 4 * (S 20 + F5 20)| < 102 / 10 ^ 15 :=
  twenty_terms_F5

/-- The fifth-power series of the *Yuktidīpikā* (ch. II, vv. 287–288):
`π/4 = 4/(1⁵+4·1) − 4/(3⁵+4·3) + 4/(5⁵+4·5) − ⋯`. -/
theorem fifth_power_series :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (4 / ((2 * k + 1) ^ 5 + 4 * (2 * k + 1)))) (π / 4) :=
  series_fifth_power

/-! ## 3. Three values of π in verse -/

/-- Mādhava's verse (*vibudha-netra-gaja-ahi-…*) reads `2827433388233`. -/
theorem madhava_verse_reads : Bhutasankhya.read madhavaPiWords = some 2827433388233 :=
  madhava_words

/-- His ratio is π to eleven decimal places… -/
theorem madhava_ratio : |(2827433388233 : ℝ) / (9 * 10 ^ 11) - π| < 3 / 10 ^ 12 :=
  madhava_ratio_close

/-- …but his circumference is not the nearest whole number: that is `…231`; his `…233` is
over two units high. -/
theorem madhava_circumference :
    2827433388230.8 < 9 * 10 ^ 11 * π ∧ 9 * 10 ^ 11 * π < 2827433388230.9 ∧
      round (9 * 10 ^ 11 * π) = 2827433388231 :=
  madhava_circumference_high

/-- Śaṅkaravarman's *Sadratnamālā* (1823) gives the circumference for diameter `10¹⁷` as
`314159265358979324`, the nearest whole number: correct to the unit, eighteen digits. -/
theorem sankaravarman_exact :
    ofIAST sadratnaIAST = some 314159265358979324 ∧
      round ((10 : ℝ) ^ 17 * π) = 314159265358979324 :=
  ⟨sadratna_words.1, sadratna_nearest⟩

/-- And Śaṅkaravarman's number is exactly what Mādhava's `√12` series gives when every fraction
is dropped as it goes (as Krishnachandran found): `354623317218212158 − 40464051859232834`. -/
theorem sankaravarman_by_truncation :
    sankaraAdded = 354623317218212158 ∧ sankaraSubtracted = 40464051859232834 ∧
      sankaraAdded - sankaraSubtracted = 314159265358979324 :=
  sadratna_by_truncation

/-! ## 4. The sine table -/

/-- The 24 quarter-lines of *śreṣṭhaṃ nāma variṣṭhānāṃ …*, read by machine, are the table. -/
theorem sine_verse_is_table :
    sineRowsIAST.map (fun s => (ofIAST s).map sexagesimal) = sineTable.map some :=
  sine_verse_gives_table

/-- Twenty-three of the 24 R-sines are the true value to the nearest third of arc… -/
theorem sine_table_23_exact : ∀ k < 24, k ≠ 3 →
    |(sineTable.getD k 0 : ℝ) - Rth * sin ((k + 1) * π / 48)| < 1 / 2 :=
  sineTable_nearest

/-- …and the 24th, R sin 15°, is one third low: the true value exceeds it by more than ½ and
less than 1. -/
theorem sine_table_fifteen :
    1 / 2 < Rth * sin (π / 12) - sineTable.getD 3 0 ∧
      Rth * sin (π / 12) - sineTable.getD 3 0 < 1 :=
  sineTable_fifteen_low

/-- The verses fix the code: `ḷa` (ള) must be 9. -/
theorem lla_nine (d : Fin 10) :
    (ofIASTWithLla d "mūlaṁ viśuddhaṁ nāḷasya" = some 19095435 ∧
      ofIASTWithLla d "gānēṣu viraḷā narāḥ" = some 20924603) ↔ (d : Nat) = 9 :=
  lla_is_nine d

/-! ## 5. Two coefficients below their nearest value, against the exact radius -/

/-- The sine verse's last coefficient is `44‴`, but `R(π/2)¹¹/11!` is between `44½‴` and
`45‴`… -/
theorem vidvan_is_low : sineCoeffs.getD 4 0 = 44 ∧ 1 / 2 < coef 11 - 44 ∧ coef 11 - 44 < 1 :=
  vidvan_low

/-- …and the cosine verse's `872′3″5‴` is likewise below `R(π/2)⁴/4!` with the exact radius,
though only just (`…05.514‴`); on Mādhava's own radius it is the nearest third
(`c4_from_madhava_radius`). -/
theorem cosine_four_is_low :
    cosineCoeffs.getD 1 0 = 3139385 ∧ 1 / 2 < coef 4 - 3139385 ∧ coef 4 - 3139385 < 1 :=
  cosine_four_low

/-- With exactly the verse's coefficients the rules return `R` and `0` at 90°, while with the
nearest thirds (exact radius) each misses by one third. Whether that is why the verse has them is
a reading, not a theorem (see `Yukti.Madhava.tail_folded` for another explanation of `44‴`). -/
theorem quadrant_exact :
    sineRule 5400 = (radius : ℚ) / 3600 ∧ cosineRule 5400 = 0 ∧
      sineRuleWith sineCoeffsNearest 5400 = (radius : ℚ) / 3600 - 1 / 3600 ∧
      cosineRuleWith cosineCoeffsNearest 5400 = 1 / 3600 :=
  ⟨sineRule_quadrant, cosineRule_quadrant, sineRule_nearest_quadrant,
    cosineRule_nearest_quadrant⟩

/-- Mādhava's sine rule is within three thirds of the true sine for every arc in the
quadrant. -/
theorem sine_rule_accurate (s : ℚ) (h0 : 0 ≤ s) (h1 : s ≤ 5400) :
    |((sineRule s : ℚ) : ℝ) - (10800 / π) * sin (s * π / 10800)| < 3 / 3600 :=
  sineRule_accurate s h0 h1

/-! ## 6. Twenty-one terms is not quite enough -/

/-- Twenty-one terms of the `√12` series miss π by between `5.8` and `5.9 × 10⁻¹²`, just over
half a unit in the eleventh decimal, so they round to `3.14159265360`; twenty-two round to
π's `3.14159265359`. -/
theorem sqrt12_twentyone :
    58 / 10 ^ 13 < sqrt12Sum 21 - π ∧ sqrt12Sum 21 - π < 59 / 10 ^ 13 ∧
      round (sqrt12Sum 21 * 10 ^ 11) = 314159265360 ∧
      round (sqrt12Sum 22 * 10 ^ 11) = 314159265359 :=
  ⟨sqrt12_err21.1, sqrt12_err21.2, sqrt12_round21, sqrt12_round22⟩

/-- Nīlakaṇṭha's series: `π = 3 + 4/(2·3·4) − 4/(4·5·6) + 4/(6·7·8) − ⋯`. -/
theorem nilakantha_series : π = 3 + ∑' k, nilakanthaTerm k := nilakantha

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

/-- What it rests on: Brahmagupta's area (shoelace area squared is `(s−a)(s−b)(s−c)(s−d)`),
Ptolemy's theorem, and the rule for a diagonal from the four sides. -/
theorem paramesvara_foundations (Q : Paramesvara.CyclicQuad) :
    Q.K ^ 2 = (Q.s - Q.a) * (Q.s - Q.b) * (Q.s - Q.c) * (Q.s - Q.d) ∧
      Q.p * Q.q = Q.a * Q.c + Q.b * Q.d ∧
      Q.p ^ 2 * (Q.a * Q.b + Q.c * Q.d) = (Q.a * Q.c + Q.b * Q.d) * (Q.a * Q.d + Q.b * Q.c) :=
  ⟨Q.brahmagupta, Q.ptolemy, Q.diagonal_p⟩

/-! ## 8. Arcsine in the *Tantrasaṅgraha* (Krishnachandran, arXiv:2411.08296) -/

/-- Read by machine, the *Laghuvivṛti*'s lookup-table verse encodes values one second higher than
the table printed in Ramasubramanian and Sriram's edition (2011, Table 2.2) and reproduced by
Krishnachandran, in exactly three entries (k = 7, 18, 23); all three words begin with *dh*, which
kaṭapayādi counts as 9. -/
theorem arcsin_table_three_readings :
    (List.range 24).filter (fun i => Arcsin.verseValues.getD i 0 != arcsinPrinted.getD i 0) =
        [6, 17, 22] ∧
      ∀ i ∈ [6, 17, 22], Arcsin.verseValues.getD i 0 = arcsinPrinted.getD i 0 + 1 :=
  Arcsin.printed_differs

/-- For 21 of the 24 entries, the verse gives, to the nearest second, the sine of the arc that
exceeds its sine by `k` seconds (stated for that arc `s`). -/
theorem arcsin_table_nearest (i : ℕ) (hi : i ∈ Arcsin.goodIdx) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 6000) (hs : Arcsin.h s = ((i + 1 : ℕ) : ℝ) / 60) :
    |(s - ((i + 1 : ℕ) : ℝ) / 60) - (Arcsin.mins (Arcsin.verseValues.getD i 0) : ℝ)| < 1 / 120 :=
  Arcsin.table_nearest i hi hs0 hs1 hs

/-- Śaṅkara Vāriyar's iteration for the arc produces the ternary-tree numbers
1, 1, 3, 12, 55, 273, 1428, 7752 (OEIS A001764) as its stable coefficients. -/
theorem variyar_iteration_coefficients :
    (∀ i ≤ 8, (Arcsin.g i).take (i + 1) = Arcsin.a001764List.take (i + 1)) ∧
      Arcsin.g 7 = Arcsin.a001764List ∧ Arcsin.g 8 = Arcsin.a001764List :=
  Arcsin.variyar_coefficients

/-- Nīlakaṇṭha's rule for large sines, on Krishnachandran's worked example: the computed arc
3646′11″14‴ has a sine within one third of 3000′. -/
theorem large_arc_rule_example :
    |Rth * sin (13126274 * π / 38880000) - 10800000| < 1 :=
  Arcsin.large_arc_example_accurate

/-! ## 9. Meter, and corrections proposed rather than applied -/

/-- All 24 quarter-lines of Mādhava's sine table scan as *anuṣṭubh*: 21 in the regular form,
lines 9 and 11 as *ma-vipulā* and line 23 as *ra-vipulā*, each with its word break where the
variant needs it. The meter confirms the transcription independently of the numbers. -/
theorem sine_table_meter :
    ((Chandas.sineForms.zipIdx.filter fun (f, _) => f != some .pathya).map fun (_, k) => k + 1) =
      [9, 11, 23] :=
  Chandas.sine_table_variants

/-- Both coefficient verses, as printed in K. V. Sarma's edition, are correct quarters of
*śārdūlavikrīḍita*; the bare code words that Wikipedia lists are not verse and do not scan. -/
theorem coefficient_verses_scan :
    (Prosody.scan vidvanPada).map (fun sc => Chandas.matchesAnceps Chandas.sardula sc.weights) =
        some true ∧
      (Prosody.scan stenaPada).map (fun sc => Chandas.matchesAnceps Chandas.sardula sc.weights) =
        some true ∧
      (Prosody.scan Chandas.sineStems).map (fun sc => Chandas.mismatches Chandas.sardula sc.weights) =
        some [5, 11] :=
  ⟨Chandas.vidvan_scans, Chandas.stena_scans, Chandas.stems_are_not_verse.1⟩

/-- R sin 15° could be made the nearest third by changing exactly one syllable, the first, to
*ca*, *ta* or *ṣa*, and in no other single-syllable way. -/
theorem fifteen_single_change :
    Emend.singleChanges [5, 1, 5, 4, 9, 8, 8, 0] 8894516 = [(0, 6)] ∧
      Emend.withDigit 6 = [.c, .t, .ssa] :=
  ⟨Emend.fifteen_emendation.2.2.1, Emend.fifteen_emendation.2.2.2.1⟩

/-- No change of a single word turns Mādhava's circumference into the nearest whole number
(for the words in our dictionary of word-numerals): a one-word copying slip does not explain the
two extra units. What Mādhava himself computed is not something this can show. -/
theorem madhava_no_single_word_fix (i : ℕ) (hi : i < 11) (w : String) :
    Bhutasankhya.read (madhavaPiWords.set i w) ≠ some 2827433388231 :=
  Emend.madhava_no_single_word i hi w

/-! ## 10. Script and calendar -/

/-- Old and new Malayalam spellings of a line read the same. -/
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

end Yukti.Findings
