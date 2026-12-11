import Yukti.Script.Prosody
import Yukti.Verses.Text
import Yukti.Numerals.Katapayadi

/-!
# Metre (*chandas*): the verses scan

A verse carries two checks on its own text. Its numbers must be right, which the rest of Yukti
checks; and its syllables must fit its metre, which this file checks. A copying slip that
changes a syllable usually breaks the metre, so the metre is an independent test of every
transcription used in the project.

Metres used here (`G` heavy, `L` light; the last syllable of a quarter is free):

* ***anuṣṭubh*** (*śloka*), 8 syllables a quarter. Even quarters: 5th light, 6th heavy, 7th
  light. Odd quarters: the usual (*pathyā*) form 5th light, 6th heavy, 7th heavy, or one of the
  recognised variants (*vipulā*): *na* (5th–7th `LLL`), *bha* (`GLL`), *ma* (`GGG`, with a word
  break after the 5th syllable), *ra* (`GLG`, 4th heavy, word break after the 4th).
* ***drutavilambita***: `LLL GLL GLL GLG` a quarter.
* ***rathoddhatā***: `GLG LLL GLG LG` a quarter.
* ***śārdūlavikrīḍita***: `GGG LLG LGL LLG GGL GGL G` a quarter.
* ***gīti*** (of the *āryā* family, counted in morae): each half-verse 30 morae, with the
  caesura after 12.

Results: all 24 quarter-lines of Mādhava's sine table are *anuṣṭubh* (21 *pathyā*, lines 9 and
11 *ma-vipulā*, line 23 *ra-vipulā*, each with its word break where the variant needs it), as are
its seventh verse and *Tantrasaṅgraha* 2.14; Mādhava's π verse is *drutavilambita* and
*Tantrasaṅgraha* 2.17 *rathoddhatā*, without a fault. Two things do not scan, and both point at
the sources, not at the authors: the cosine-coefficient verse as Wikipedia gives it fails at one
syllable, which the visarga of a dropped case ending restores; and the last half-line of the
*Laghuvivṛti*'s arcsine verse has 31 morae, one too many.
-/

namespace Yukti.Chandas

open Yukti.Prosody Yukti.Verses

/-- Does a quarter match a pattern, its last syllable being free? -/
def matchesAnceps (p w : List W) : Bool :=
  p.length == w.length && (p.dropLast.zip w.dropLast).all fun (a, b) => a == b

/-- The positions (counting from 0) where a quarter departs from a pattern, not counting the
free last syllable. -/
def mismatches (p w : List W) : List Nat :=
  ((p.dropLast.zip w.dropLast).zipIdx.filter fun ((a, b), _) => a != b).map (·.2)

/-! ## *Anuṣṭubh* -/

/-- The forms an *anuṣṭubh* quarter can take. -/
inductive AnuForm where
  | pathya
  | na
  | bha
  | ma
  | ra
  deriving DecidableEq, Repr

/-- Classify quarter `q` (counting from 0: quarters 0 and 2 are the odd ones) of an
*anuṣṭubh* verse; `none` if it does not scan. -/
def anuPada (q : Nat) (sc : Scan) : Option AnuForm :=
  let w := sc.weights
  if w.length ≠ 8 then none else
  let s5 := w[4]?
  let s6 := w[5]?
  let s7 := w[6]?
  if q % 2 = 1 then
    if s5 = some .L ∧ s6 = some .G ∧ s7 = some .L then some .pathya else none
  else if s5 = some .L ∧ s6 = some .G ∧ s7 = some .G then some .pathya
  else if s5 = some .L ∧ s6 = some .L ∧ s7 = some .L then some .na
  else if s5 = some .G ∧ s6 = some .L ∧ s7 = some .L then some .bha
  else if s5 = some .G ∧ s6 = some .G ∧ s7 = some .G ∧ 5 ∈ sc.wordEnds then some .ma
  else if s5 = some .G ∧ s6 = some .L ∧ s7 = some .G ∧ w[3]? = some .G ∧ 4 ∈ sc.wordEnds then
    some .ra
  else none

/-- The form of each quarter-line of Mādhava's sine table (row `k` is quarter `k mod 4` of its
verse, counting from 0). -/
def sineForms : List (Option AnuForm) :=
  sineRowsIAST.zipIdx.map fun (s, k) => (scan s).bind (anuPada (k % 4))

/-- **Mādhava's sine table scans.** All 24 quarter-lines of *śreṣṭhaṃ nāma variṣṭhānāṃ …* are
correct *anuṣṭubh*: 21 in the usual form, lines 9 (*mūlaṃ viśuddhaṃ nāḷasya*) and 11
(*aśuddhiguptā corāśrīḥ*) in the *ma* variant and line 23 (*kanyāgāre nāgavallī*) in the *ra*
variant, each with its word break where the variant requires. The transcription passes a test
that has nothing to do with its numbers. -/
theorem sine_table_scans :
    sineForms =
      [some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
       some .pathya, some .pathya, some .ma, some .pathya, some .ma, some .pathya,
       some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
       some .pathya, some .pathya, some .pathya, some .pathya, some .ra, some .pathya] := by
  decide +kernel

/-- Exactly three quarter-lines of the sine table use a variant form: lines 9, 11 and 23. -/
theorem sine_table_variants :
    ((sineForms.zipIdx.filter fun (f, _) => f != some .pathya).map fun (_, k) => k + 1) =
      [9, 11, 23] := by
  decide +kernel

/-- The seventh verse of the sine table (*tatparādikalāntāstu …*) is regular *anuṣṭubh*. -/
theorem sine_verse_seven_scans :
    (sineVerse7Padas.zipIdx.map fun (s, k) => (scan s).bind (anuPada k)) =
      [some .pathya, some .pathya, some .pathya, some .pathya] := by
  decide +kernel

/-- The whole of *Tantrasaṅgraha* 2.14, read as one continuous verse, in quarters of 8. -/
def ts214Scan : Option Scan := scan (" ".intercalate ts214Padas)

/-- ***Tantrasaṅgraha* 2.14 scans** as regular *anuṣṭubh*, read continuously and cut into
quarters of eight syllables. (The quarter-lines in `ts214Padas` are cut after 6 syllables in the
first line; the true break is after *jyayorāsannayorbheda-*.) -/
theorem ts214_scans :
    ts214Scan.map (fun sc => (quarters 8 sc).zipIdx.map fun (q, k) => anuPada k q) =
      some [some .pathya, some .pathya, some .pathya, some .pathya] := by
  decide +kernel

/-! ## *Drutavilambita* and *rathoddhatā* -/

/-- *Drutavilambita*: `LLL GLL GLL GLG`. -/
def drutavilambita : List W := pat "LLLGLLGLLGLG"

/-- *Rathoddhatā*: `GLG LLL GLG LG`. -/
def rathoddhata : List W := pat "GLGLLLGLGLG"

/-- **Mādhava's π verse is flawless *drutavilambita*.** Both lines of *vibudhanetragajāhi…* and
*navanikharvamite …* split into two quarters of twelve syllables, and every quarter has the
pattern `LLL GLL GLL GLG`. -/
theorem madhava_pi_verse_scans :
    madhavaPiVerse.map (fun l => (scan l).map fun sc =>
        (quarters 12 sc).map fun q => matchesAnceps drutavilambita q.weights) =
      [some [true, true], some [true, true]] := by
  decide +kernel

/-- ***Tantrasaṅgraha* 2.17 is *rathoddhatā*.** Somayājī's rule for the sine of a small arc
(*śiṣṭacāpaghanaṣaṣṭhabhāgato …*): all four quarters have the pattern `GLG LLL GLG LG`. -/
theorem ts217_scans :
    ts217Padas.map (fun p => (scan p).map fun sc => matchesAnceps rathoddhata sc.weights) =
      [some true, some true, some true, some true] := by
  decide +kernel

/-! ## *Śārdūlavikrīḍita*: the coefficient verses, and why a word list is not a verse -/

/-- *Śārdūlavikrīḍita*: `GGG LLG LGL LLG GGL GGL G`. -/
def sardula : List W := pat "GGGLLGLGLLLGGGLGGLG"

/-- **The sine-coefficient verse scans.** *vidvāṃs tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiro*,
as printed in K. V. Sarma's edition, is a correct quarter of *śārdūlavikrīḍita*. -/
theorem vidvan_scans : (scan vidvanPada).map (fun sc => matchesAnceps sardula sc.weights) =
    some true := by
  decide +kernel

/-- **The cosine-coefficient verse scans.** *stenaḥ strīpiśunaḥ sugandhinaganud
bhadrāṅgabhavyāsano*, as printed in K. V. Sarma's edition, is a correct quarter of
*śārdūlavikrīḍita*. -/
theorem stena_scans : (scan stenaPada).map (fun sc => matchesAnceps sardula sc.weights) =
    some true := by
  decide +kernel

/-- The sine code words as Wikipedia (*Madhava series*) and Bag (1976) list them: bare stems,
without case endings. -/
def sineStems : String := "vidvān tunnabala kavīśanicaya sarvārthaśīlasthiro"

/-- The cosine code words as Wikipedia and Bag list them. -/
def cosineStems : String := "stena strīpiśuna sugandhinaganud bhadrāṅgabhavyāsana"

/-- **A list of code words is not a verse.** Joined as listed, the bare stems miss the metre: the
sine words at the 6th and 12th syllables, the cosine words at the 6th, each time where a case
ending (a visarga) makes the syllable heavy in the printed verse. The endings carry no digit, so
the numbers are the same either way. (An earlier version of this library compared the edited sine
quarter with the cosine stems, and wrongly reported a "dropped ending" in the source.) -/
theorem stems_are_not_verse :
    (scan sineStems).map (fun sc => mismatches sardula sc.weights) = some [5, 11] ∧
      (scan cosineStems).map (fun sc => mismatches sardula sc.weights) = some [5] ∧
      Katapayadi.digitsOfIAST .last sineStems = Katapayadi.digitsOfIAST .last vidvanPada ∧
      Katapayadi.digitsOfIAST .last cosineStems = Katapayadi.digitsOfIAST .last stenaPada := by
  decide +kernel

/-! ## *Gīti*: one mora too many -/

/-- A *gīti* half-verse: 30 morae, with the caesura falling after 12. -/
def gitiHalf (sc : Scan) : Bool := morae sc.weights == 30 && (moraPrefix sc.weights).contains 12

/-- **The arcsine verse is *gīti*, except for one half-line.** The *Laghuvivṛti*'s lookup-table
verse (*lavaṇaṃ nindyaṃ kapilā gopī …*) has six half-lines. The first five have 30 morae each,
with the caesura after 12, as *gīti* requires; the sixth (*śreṣṭhakaḷatramamāśādhātrī
dhūpo'gnīnāmbutilavanagaḥ*) has 31. That flags a probable variant reading or transcription slip
in that half-line; it is recorded here, not corrected. -/
theorem arcsin_verse_meter :
    arcsinVerse.map (fun l => (scan l).map fun sc => morae sc.weights) =
        [some 30, some 30, some 30, some 30, some 30, some 31] ∧
      arcsinVerse.map (fun l => (scan l).map gitiHalf) =
        [some true, some true, some true, some true, some true, some false] ∧
      arcsinVerse.map (fun l => (scan l).map fun sc => (moraPrefix sc.weights).contains 12) =
        [some true, some true, some true, some true, some true, some true] := by
  decide +kernel

end Yukti.Chandas
