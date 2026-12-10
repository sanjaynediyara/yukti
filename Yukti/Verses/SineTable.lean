import Yukti.Numerals.Katapayadi
import Yukti.Madhava.Data
import Yukti.Verses.Text

/-!
# Mādhava's sine table, read from the verse

Mādhava gave the 24 R-sines of the quadrant as six verses (*śreṣṭhaṃ nāma variṣṭhānāṃ …*),
each quarter-line a number in kaṭapayādi: eight syllables, read right to left, as arcminutes
(four digits), seconds (two) and thirds (two). A seventh verse says what they are:

> *tatparādikalāntās tu mahājyā mādhavoditāḥ /
>  svasvapūrvaviśuddhe tu śiṣṭās tatkhaṇḍamaurvikāḥ*

"These are the great sines stated by Mādhava, from thirds up to arcminutes. Each less the one
before gives the sine-differences."

This file proves that the words, read by machine in three scripts, are exactly the numbers in
`Yukti.Madhava.sineTable`, whose accuracy `Yukti.Madhava.SineTable` checks against the true sine.
Along the way the verses settle a question about the code itself: what `ḷa` (ള) is worth.
-/

namespace Yukti.Verses

open Yukti.Katapayadi Yukti.Madhava

/-- Read in romanisation, every line gives the number the source prints. -/
theorem sine_rows_iast : sineRowsIAST.map ofIAST = sineRowsPrinted.map some := by
  decide +kernel

/-- Read in Devanagari, every line gives the same numbers. -/
theorem sine_rows_devanagari :
    sineRowsDevanagari.map ofDevanagari = sineRowsPrinted.map some := by
  decide +kernel

/-- Read in Malayalam script, every line gives the same numbers. -/
theorem sine_rows_malayalam :
    sineRowsMalayalam.map ofMalayalam = sineRowsPrinted.map some := by
  decide +kernel

/-- The printed numbers, as arcminutes, seconds and thirds, are exactly the table
`Yukti.Madhava.sineTable` (in thirds). -/
theorem sine_rows_are_table : sineRowsPrinted.map sexagesimal = sineTable := by decide

/-- **The verse is the table.** Read by machine, the 24 quarter-lines give the 24 numbers
whose accuracy is checked in `Yukti.Madhava.SineTable`; no step from words to numbers is
taken on trust. -/
theorem sine_verse_gives_table :
    sineRowsIAST.map (fun s => (ofIAST s).map sexagesimal) = sineTable.map some := by
  decide +kernel

/-- **`ḷa` must be 9.** Two lines of the table use `ḷa` (ള): *mūlaṁ viśuddhaṁ nāḷasya*
(33¾°) and *gānēṣu viraḷā narāḥ* (37½°). Of the ten digits `ḷa` could stand for, exactly one
makes both lines give the printed numbers: 9, the place `ḷa` takes after `ha` in the Malayalam
order of the alphabet. -/
theorem lla_is_nine (d : Fin 10) :
    (ofIASTWithLla d "mūlaṁ viśuddhaṁ nāḷasya" = some 19095435 ∧
      ofIASTWithLla d "gānēṣu viraḷā narāḥ" = some 20924603) ↔ (d : Nat) = 9 := by
  revert d; decide +kernel

/-! ## Old and new Malayalam spelling

Malayalam has written a bare `r`, `l`, `n`, `ṇ`, `ḷ` or `k` in three ways: with the
*candrakkala* (`ര്`), as a *chillu* letter made of the consonant, *candrakkala* and a
zero-width joiner (`ര്‍`, before Unicode 5.1), and as a single *chillu* character (`ർ`).
Modern spelling also writes a final `m` as *anusvāra* (`ം`). None of this changes a sound,
and none of it changes the number. -/

/-- The line for 7½° in three Malayalam spellings: the *candrakkala* form produced from the
Devanagari, the joiner form of older text, and the atomic chillu of modern text. -/
theorem malayalam_chillu_spellings :
    ofMalayalam "ഹിമാദ്രിര്വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിര്‍വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിർവേദഭാവനഃ" = some 4484258 := by
  decide +kernel

/-- The line for 15°, with a final `m` written as *candrakkala* `മ്` or as *anusvāra* `ം`. -/
theorem malayalam_final_m :
    ofMalayalam "മധ്യമം വിദ്ധി ദോഹനമ്" = some 8894515 ∧
    ofMalayalam "മധ്യമം വിദ്ധി ദോഹനം" = some 8894515 := by
  decide +kernel

/-! ## The coefficient verses -/

/-- *vidvān tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiraḥ nirviddhāṅganarendraruṅ* gives the
five sine coefficients of `Yukti.Madhava.sineCoeffs`, smallest first. -/
theorem sine_coeff_verse :
    sineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) = sineCoeffs.reverse.map some := by
  decide +kernel

/-- *stena strīpiśuna sugandhinaganud bhadrāṅgabhavyāsana mīnāṅgonarasiṃha unadhanakṛdbhureva*
gives the six cosine coefficients of `Yukti.Madhava.cosineCoeffs`, smallest first. -/
theorem cosine_coeff_verse :
    cosineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) =
      cosineCoeffs.reverse.map some := by
  decide +kernel

/-- The coefficient verses written in Malayalam script give the same numbers. -/
theorem coeff_verses_malayalam :
    sineCoeffWordsMalayalam.map (fun s => (ofMalayalam s).map sexagesimal) =
        sineCoeffs.reverse.map some ∧
      cosineCoeffWordsMalayalam.map (fun s => (ofMalayalam s).map sexagesimal) =
        cosineCoeffs.reverse.map some := by
  decide +kernel

end Yukti.Verses
