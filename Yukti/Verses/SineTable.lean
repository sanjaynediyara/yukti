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
Along the way the table confirms what `ḷa` (ള) is worth.
-/

namespace Yukti.Verses

open Yukti.Katapayadi Yukti.Madhava

/-- Read in romanisation (ISO 15919), each of the 24 quarter-lines of Mādhava's sine table gives
the number printed for it in the source (Wikipedia, *Madhava's sine table*, after C. K. Raju
2007). -/
theorem sine_rows_iast : sineRowsIAST.map ofIAST = sineRowsPrinted.map some := by
  decide +kernel

/-- Read in Devanagari, every line gives the same numbers. -/
theorem sine_rows_devanagari :
    sineRowsDevanagari.map ofDevanagari = sineRowsPrinted.map some := by
  decide +kernel

/-- Read in Malayalam script, every line gives the same numbers. The Malayalam is generated from
the Devanagari and put into modern spelling (chillu letters, *anusvāra* for a final `m` and for
the nasal before `g` and `b`); this checks that the generated text still reads the same numbers. -/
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

/-- **The sine table confirms `ḷa` = 9.** Two lines of the table use `ḷa` (ള): *mūlaṁ viśuddhaṁ
nāḷasya* (33¾°) and *gānēṣu viraḷā narāḥ* (37½°). Of the ten digits `ḷa` could stand for, exactly
one makes both lines give the printed numbers: 9, the place `ḷa` takes after `ha` in the Malayalam
order of the alphabet. By itself this is a statement about one decimal place, and the printed
numbers were decoded with `ḷa` as 9. What makes it evidence is that those numbers are the table
(`sine_rows_are_table`) and that these two entries are the true R-sines to the nearest third
(`Yukti.Madhava.sineTable_nearest`): any other digit for `ḷa` would put a wrong digit in the
arcminutes. -/
theorem lla_is_nine (d : Fin 10) :
    (ofIASTWithLla d "mūlaṁ viśuddhaṁ nāḷasya" = some 19095435 ∧
      ofIASTWithLla d "gānēṣu viraḷā narāḥ" = some 20924603) ↔ (d : Nat) = 9 := by
  revert d; decide +kernel

/-! ## Malayalam encodings and spellings

Unicode text has encoded a bare `r`, `l`, `n`, `ṇ`, `ḷ` or `k` in three ways: as the consonant
with *candrakkala* (`ര്`), which is what a letter-for-letter copy of the Devanagari gives; as a
*chillu* made of the consonant, *candrakkala* and a zero-width joiner (`ര്‍`, the encoding
before Unicode 5.1); and as a single *chillu* character (`ർ`). The reader gives all three the
same sounds wherever they stand (`Yukti.Script.malayalam_chillu_anywhere`);
`malayalam_chillu_sounds` checks it on a line of the table. Traditional orthography also writes
an `r` before a consonant with the dot reph `ൎ`, which the reader treats the same way
(`malayalam_dot_reph`).

Malayalam also writes a line-final `m` as *anusvāra* (`ം`), where a letter-for-letter copy of
the Devanagari gives `മ്`, and the nasal before `g` and `b` as *anusvāra* (`ംഗ`, `ംബ`). The
reader gives *anusvāra* no sound, so these are not the same sounds. They give the same number
wherever the bare nasal carries no digit: at the end of a line (`malayalam_final_m`), and before
another consonant, since the last consonant of a cluster is the one that counts
(`malayalam_nasal_spellings`). Before a word that begins with a vowel a final `m` would count,
and no decoded line has that. -/

/-- The line for 7½° in three Unicode encodings, the *candrakkala* form produced from the
Devanagari, the joiner form of text encoded before Unicode 5.1 and the atomic chillu, gives the
same number. -/
theorem malayalam_chillu_spellings :
    ofMalayalam "ഹിമാദ്രിര്വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിര്‍വേദഭാവനഃ" = some 4484258 ∧
    ofMalayalam "ഹിമാദ്രിർവേദഭാവനഃ" = some 4484258 := by
  decide +kernel

/-- **The three chillu spellings are the same sounds.** For the line for 7½°, and for each of the
nine chillu letters on its own, the *candrakkala* spelling and the joiner spelling read as the
same sounds as the atomic chillu. (Numbers alone cannot show this: a bare consonant carries no
digit, so even a wrong chillu would give the same number.) -/
theorem malayalam_chillu_sounds :
    Yukti.Script.brahmic .malayalam "ഹിമാദ്രിര്വേദഭാവനഃ" =
        Yukti.Script.brahmic .malayalam "ഹിമാദ്രിർവേദഭാവനഃ" ∧
      Yukti.Script.brahmic .malayalam "ഹിമാദ്രിര്‍വേദഭാവനഃ" =
        Yukti.Script.brahmic .malayalam "ഹിമാദ്രിർവേദഭാവനഃ" ∧
      ∀ p ∈ [("ണ", "ൺ"), ("ന", "ൻ"), ("ര", "ർ"), ("ല", "ൽ"), ("ള", "ൾ"), ("ക", "ൿ"),
          ("മ", "ൔ"), ("യ", "ൕ"), ("ഴ", "ൖ")],
        Yukti.Script.brahmic .malayalam (p.1 ++ "്") = Yukti.Script.brahmic .malayalam p.2 ∧
          Yukti.Script.brahmic .malayalam (p.1 ++ "്‍") = Yukti.Script.brahmic .malayalam p.2 := by
  decide +kernel

/-- The line for 7½° written with the dot reph `ൎ` (U+0D4E) for the `r` before `va` gives the
same number and the same sounds as with the chillu `ർ`. -/
theorem malayalam_dot_reph :
    ofMalayalam "ഹിമാദ്രിൎവേദഭാവനഃ" = some 4484258 ∧
      Yukti.Script.brahmic .malayalam "ഹിമാദ്രിൎവേദഭാവനഃ" =
        Yukti.Script.brahmic .malayalam "ഹിമാദ്രിർവേദഭാവനഃ" := by
  decide +kernel

/-- The line for 15°, with its final `m` written as *candrakkala* `മ്` or as *anusvāra* `ം`, gives
the same number: the bare `m` at the end of the line carries no digit. -/
theorem malayalam_final_m :
    ofMalayalam "മധ്യമം വിദ്ധി ദോഹനമ്" = some 8894515 ∧
    ofMalayalam "മധ്യമം വിദ്ധി ദോഹനം" = some 8894515 := by
  decide +kernel

/-- **The respelled nasals read alike.** In lines 6, 19 and 20 the Malayalam writes the nasal
before `b` or `g` as *anusvāra* (`ംബ`, `ംഗ`), where a letter-for-letter copy of the Devanagari
has `മ്ബ` or `ങ്ഗ` (line 19 also differs in `ൌ` and `ര്`). Both spellings of each line give the
printed number: the nasal is not the last consonant of its cluster, so it carries no digit. -/
theorem malayalam_nasal_spellings :
    sineRowsMalayalam.getD 5 "" = "ഛന്നഭോഗാശയാംബികാ" ∧
      sineRowsMalayalam.getD 18 "" = "രാത്രൗ ദർപണമഭ്രാംഗം" ∧
      sineRowsMalayalam.getD 19 "" = "നാഗസ്തുംഗനഖോ ബലീ" ∧
      ofMalayalam "ഛന്നഭോഗാശയാമ്ബികാ" = some 13153407 ∧
      ofMalayalam "ഛന്നഭോഗാശയാംബികാ" = some 13153407 ∧
      ofMalayalam "രാത്രൌ ദര്പണമഭ്രാങ്ഗം" = some 32551822 ∧
      ofMalayalam "രാത്രൗ ദർപണമഭ്രാംഗം" = some 32551822 ∧
      ofMalayalam "നാഗസ്തുങ്ഗനഖോ ബലീ" = some 33203630 ∧
      ofMalayalam "നാഗസ്തുംഗനഖോ ബലീ" = some 33203630 := by
  decide +kernel

/-! ## The coefficient verses -/

/-- The five words *vidvāṃs tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiro nirviddhāṅganarendraruṅ*
(`sineCoeffWords`, as in K. V. Sarma's edition) give the five sine coefficients of
`Yukti.Madhava.sineCoeffs`, smallest first. -/
theorem sine_coeff_verse :
    sineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) = sineCoeffs.reverse.map some := by
  decide +kernel

/-- The six words *stenaḥ strīpiśunaḥ sugandhinaganud bhadrāṅgabhavyāsano mīnāṅgo narasiṃha
ūnadhanakṛdbhūreva* (`cosineCoeffWords`, as in K. V. Sarma's edition) give the six coefficients
of the versine rule, `Yukti.Madhava.cosineCoeffs`, smallest first. -/
theorem cosine_coeff_verse :
    cosineCoeffWords.map (fun s => (ofIAST s).map sexagesimal) =
      cosineCoeffs.reverse.map some := by
  decide +kernel

/-- The eleven coefficient words, transliterated into Malayalam script from the romanisation by
`tools/gen_verses.py`, give the same numbers: a check of the Malayalam reader, not an independent
text. -/
theorem coeff_verses_malayalam :
    sineCoeffWordsMalayalam.map (fun s => (ofMalayalam s).map sexagesimal) =
        sineCoeffs.reverse.map some ∧
      cosineCoeffWordsMalayalam.map (fun s => (ofMalayalam s).map sexagesimal) =
        cosineCoeffs.reverse.map some := by
  decide +kernel

end Yukti.Verses
