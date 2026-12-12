import Yukti.Script.Prosody
import Yukti.Verses.Text
import Yukti.Numerals.Katapayadi

/-!
# Metre (*chandas*): the verses scan

A verse carries two checks on its own text. Its numbers must be right, which the rest of Yukti
checks; and its syllables must fit its metre, which this file checks. A copying slip that
changes a syllable often breaks the metre, so the metre is an independent test of every
transcription used in the project. It is a partial test. It sees how many syllables a line has
and which are heavy, not which consonant stands in a syllable, nor which vowel of a given length.
And a metre fixes only some of the weights: in *anuṣṭubh* the test below checks the 5th to 7th
syllables of each quarter and two conditions on the 2nd to 4th, so most changes of vowel length
in the first four syllables go unseen.

Metres used here (`G` heavy, `L` light; the last syllable of a quarter is free):

* ***anuṣṭubh*** (*śloka*), 8 syllables a quarter, the first and last free. Even quarters: 5th
  light, 6th heavy, 7th light. Odd quarters: the usual (*pathyā*) form 5th light, 6th heavy, 7th
  heavy, or one of the recognised variants (*vipulā*): *na* (5th–7th `LLL`), *bha* (`GLL`), *ma*
  (`GGG`, with a word break after the 5th syllable), *ra* (`GLG`, 4th heavy, word break after the
  4th). In every quarter the 2nd and 3rd syllables are not both light, and in even quarters the
  2nd to 4th are not `GLG`. The finer preferences for the syllables before a *vipulā* are not
  tested.
* ***drutavilambita***: `LLL GLL GLL GLG` a quarter.
* ***rathoddhatā***: `GLG LLL GLG LG` a quarter.
* ***śārdūlavikrīḍita***: `GGG LLG LGL LLG GGL GGL G` a quarter, with a caesura after the 12th
  syllable.
* ***gīti*** (of the *āryā* family, counted in morae): each half-verse is seven feet (*gaṇa*) of
  four morae (`GG`, `LLG`, `GLL`, `LGL` or `LLLL`) and a final syllable, counted heavy whatever its
  length (Piṅgala 1.10), 30 morae in all; no odd foot is `LGL`, and the sixth is `LGL` or `LLLL`.
  Piṅgala's rules on where words begin (a word starts at the second syllable of a sixth foot
  `LLLL`, and at the first of a seventh foot `LLLL`) are not tested.

Results: all 24 quarter-lines of Mādhava's sine table are *anuṣṭubh* (21 *pathyā*, lines 9 and
11 *ma-vipulā*, line 23 *ra-vipulā*, each with its word break where the variant needs it), as are
its seventh verse and *Tantrasaṅgraha* 2.14; Mādhava's π verse is *drutavilambita* and
*Tantrasaṅgraha* 2.17 *rathoddhatā*, without a fault; the first quarters of the two
coefficient verses, as printed in K. V. Sarma's edition (read from a transcription of its page
images, which we have not checked against the print), are *śārdūlavikrīḍita*, each with a word
break at the caesura. Two things do not scan: the coefficient words as Wikipedia lists them, bare
stems without case endings, which are a word list and not a verse; and the last half-line of the
*Laghuvivṛti*'s arcsine verse as quoted, which has 31 morae, one too many. With one long vowel
made short (*agninā* for *agnīnām*) that half-line would scan and still give the same number;
`Yukti.Emend.arcsin_agnina` records this as a proposal, and the text here is not changed.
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
*anuṣṭubh* verse; `none` if it does not scan. Checked: eight syllables; the 2nd and 3rd not both
light; in even quarters the 2nd to 4th not `GLG`; the 5th to 7th as the form requires; for *ma*
a word break after the 5th, and for *ra* a heavy 4th and a word break after it. The 1st and 8th
are free. -/
def anuPada (q : Nat) (sc : Scan) : Option AnuForm :=
  let w := sc.weights
  if w.length ≠ 8 then none else
  if w[1]? = some .L ∧ w[2]? = some .L then none else
  if q % 2 = 1 ∧ w[1]? = some .G ∧ w[2]? = some .L ∧ w[3]? = some .G then none else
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

/-- **Mādhava's sine table scans.** All 24 quarter-lines of *śreṣṭhaṃ nāma variṣṭhānāṃ …* pass
the *anuṣṭubh* test of `anuPada`: 21 in the usual form, lines 9 (*mūlaṃ viśuddhaṃ nāḷasya*) and
11 (*aśuddhiguptā coraśrīḥ*) in the *ma* variant and line 23 (*kanyāgāre nāgavallī*) in the *ra*
variant, each with its word break where the variant requires. The transcription passes a test
that has nothing to do with its numbers. The test is partial. It cannot see one consonant put
for another, or one vowel for another of the same length; and of the first four syllables it
checks only the two conditions in `anuPada`, so most changes of vowel length there go unseen. -/
theorem sine_table_scans :
    sineForms =
      [some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
       some .pathya, some .pathya, some .ma, some .pathya, some .ma, some .pathya,
       some .pathya, some .pathya, some .pathya, some .pathya, some .pathya, some .pathya,
       some .pathya, some .pathya, some .pathya, some .pathya, some .ra, some .pathya] := by
  decide +kernel

/-- Exactly three quarter-lines of the sine table are not in the usual (*pathyā*) form: lines 9,
11 and 23, each of them a variant (`sine_table_scans`). -/
theorem sine_table_variants :
    ((sineForms.zipIdx.filter fun (f, _) => f != some .pathya).map fun (_, k) => k + 1) =
      [9, 11, 23] := by
  decide +kernel

/-- **Two variant readings change nothing these checks can see.** The OCR of the 1958
*Laghuvivṛti* edition (see `sineRowsIAST`) reads *śaśī rātrau himāhārō* for our *śaśī rātrau
himāhārau* (line 15) and *chāyālayō gajō nīlō* for our *chāyā layō gajō nīlō* (line 17). Each
variant gives the same number, the same syllable weights and the same *anuṣṭubh* form as our
line. -/
theorem sine_variants_agree :
    sineRowsIAST.getD 14 "" = "śaśī rātrau himāhārau" ∧
      sineRowsIAST.getD 16 "" = "chāyā layō gajō nīlō" ∧
      Katapayadi.ofIAST "śaśī rātrau himāhārō" = Katapayadi.ofIAST (sineRowsIAST.getD 14 "") ∧
      Katapayadi.ofIAST "chāyālayō gajō nīlō" = Katapayadi.ofIAST (sineRowsIAST.getD 16 "") ∧
      (scan "śaśī rātrau himāhārō").map (·.weights) =
        (scan (sineRowsIAST.getD 14 "")).map (·.weights) ∧
      (scan "chāyālayō gajō nīlō").map (·.weights) =
        (scan (sineRowsIAST.getD 16 "")).map (·.weights) ∧
      (scan "śaśī rātrau himāhārō").bind (anuPada 2) = sineForms.getD 14 none ∧
      (scan "chāyālayō gajō nīlō").bind (anuPada 0) = sineForms.getD 16 none := by
  decide +kernel

/-- The seventh verse of the sine table (*tatparādikalāntāstu …*) is regular *anuṣṭubh*. -/
theorem sine_verse_seven_scans :
    (sineVerse7Padas.zipIdx.map fun (s, k) => (scan s).bind (anuPada k)) =
      [some .pathya, some .pathya, some .pathya, some .pathya] := by
  decide +kernel

/-- The whole of *Tantrasaṅgraha* 2.14, read as one continuous verse, in quarters of 8. -/
def ts214Scan : Option Scan := scan (" ".intercalate ts214Padas)

/-- ***Tantrasaṅgraha* 2.14 scans** as regular *anuṣṭubh*, read continuously and cut into
quarters of eight syllables. -/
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

/-- ***Tantrasaṅgraha* 2.17 is *rathoddhatā*.** Nīlakaṇṭha's rule for the sine of a small arc
(*śiṣṭacāpaghanaṣaṣṭhabhāgato …*): all four quarters have the pattern `GLG LLL GLG LG`. -/
theorem ts217_scans :
    ts217Padas.map (fun p => (scan p).map fun sc => matchesAnceps rathoddhata sc.weights) =
      [some true, some true, some true, some true] := by
  decide +kernel

/-! ## *Śārdūlavikrīḍita*: the coefficient verses, and why a word list is not a verse -/

/-- *Śārdūlavikrīḍita*: `GGG LLG LGL LLG GGL GGL G`. -/
def sardula : List W := pat "GGGLLGLGLLLGGGLGGLG"

/-- **The first quarter of the sine-coefficient verse scans.** *vidvāṃs tunnabalaḥ
kavīśanicayaḥ sarvārthaśīlasthiro*, as printed in K. V. Sarma's edition (read from a
transcription of its page images, not checked by us against the print), has the syllable weights
of a quarter of *śārdūlavikrīḍita*. Its word break at the caesura is `coefficient_verses_caesura`;
the other quarters of the verse are not tested. -/
theorem vidvan_scans : (scan vidvanPada).map (fun sc => matchesAnceps sardula sc.weights) =
    some true := by
  decide +kernel

/-- **The first quarter of the versine-coefficient verse scans.** *stenaḥ strīpiśunaḥ
sugandhinaganud bhadrāṅgabhavyāsano*, as printed in K. V. Sarma's edition (read from the same
transcription), has the syllable weights of a quarter of *śārdūlavikrīḍita*. -/
theorem stena_scans : (scan stenaPada).map (fun sc => matchesAnceps sardula sc.weights) =
    some true := by
  decide +kernel

/-- In both first quarters a word ends after the 12th syllable, where *śārdūlavikrīḍita* has its
caesura (*vidvāṃs tunnabalaḥ kavīśanicayaḥ | sarvārthaśīlasthiro*, *stenaḥ strīpiśunaḥ
sugandhinaganud | bhadrāṅgabhavyāsano*). -/
theorem coefficient_verses_caesura :
    (scan vidvanPada).map (fun sc => sc.wordEnds.contains 12) = some true ∧
      (scan stenaPada).map (fun sc => sc.wordEnds.contains 12) = some true := by
  decide +kernel

/-- The sine code words as Wikipedia (*Madhava series*) and Bag (1976) list them: bare stems,
without case endings. -/
def sineStems : String := "vidvān tunnabala kavīśanicaya sarvārthaśīlasthiro"

/-- The versine code words as Wikipedia and Bag list them. -/
def cosineStems : String := "stena strīpiśuna sugandhinaganud bhadrāṅgabhavyāsana"

/-- **A list of code words is not a verse.** Joined as listed, the bare stems miss the metre: the
sine words at the 6th and 12th syllables, the versine words at the 6th, each time where a case
ending (a visarga) makes the syllable heavy in the printed verse. The endings carry no digit, so
the numbers are the same either way. (An earlier version of this library compared the edited sine
quarter with the versine stems, and wrongly reported a "dropped ending" in the source.) -/
theorem stems_are_not_verse :
    (scan sineStems).map (fun sc => mismatches sardula sc.weights) = some [5, 11] ∧
      (scan cosineStems).map (fun sc => mismatches sardula sc.weights) = some [5] ∧
      Katapayadi.digitsOfIAST .last sineStems = Katapayadi.digitsOfIAST .last vidvanPada ∧
      Katapayadi.digitsOfIAST .last cosineStems = Katapayadi.digitsOfIAST .last stenaPada := by
  decide +kernel

/-! ## *Gīti*: one mora too many -/

/-- Cut a line's weights into feet (*gaṇa*) of four morae, from the start; what is left at the end
is a last, shorter group. `none` if a heavy syllable straddles the end of a foot. -/
def ganas (ws : List W) : Option (List (List W)) :=
  (ws.foldl (fun st w => st.bind fun (done, cur, m) =>
      let m' := m + (match w with | .L => 1 | .G => 2)
      if m' < 4 then some (done, cur ++ [w], m')
      else if m' = 4 then some (done ++ [cur ++ [w]], [], 0)
      else none) (some ([], [], 0))).map
    fun (done, cur, _) => if cur.isEmpty then done else done ++ [cur]

/-- A *gīti* half-verse: seven feet of four morae and a final syllable, counted heavy whatever
its length (Piṅgala 1.10, *g ante*), 30 morae in all; no odd foot (the 1st, 3rd, 5th, 7th) is
`LGL`, and the sixth is `LGL` or `LLLL`. Word breaks are not tested: neither the break after the
third foot nor Piṅgala's rules for a sixth or seventh foot `LLLL` (4.18–4.19). -/
def gitiHalf (sc : Scan) : Bool :=
  match ganas (sc.weights.dropLast ++ [.G]) with
  | some gs =>
      gs.length == 8 && gs.getLast? == some [.G] &&
        ([0, 2, 4, 6].all fun i => gs[i]? != some (pat "LGL")) &&
        (gs[5]? == some (pat "LGL") || gs[5]? == some (pat "LLLL"))
  | none => false

/-- Does a word end where the `m`-th mora ends? -/
def breakAtMora (m : Nat) (sc : Scan) : Bool :=
  (moraPrefix sc.weights).zipIdx.any fun (p, i) => p == m && sc.wordEnds.contains (i + 1)

/-- **The arcsine verse is *gīti*, except for one half-line.** The *Laghuvivṛti*'s lookup-table
verse (*lavaṇaṃ nindyaṃ kapilā gopī …*) has six half-lines. The first five are correct *gīti*
halves by the test of `gitiHalf`: 30 morae in seven feet of four and a final heavy syllable, with
the sixth foot `LGL` (or `LLLL`) and no odd foot `LGL`. The sixth (*śreṣṭhakaḷatramamāśādhātrī
dhūpo'gnīnāmbutilavanagaḥ*) has 31 morae. In all six a syllable ends at the 12th mora, the end of
the third foot (for the first five this already follows from their division into feet). In the
usual (*pathyā*) form of the metre a quarter, and so a word, ends there (Piṅgala 4.22); as
written, only the first two half-lines have a word break there. The scan sees only spaces, so a
break between the members of a compound is not counted. The
extra mora flags a probable variant reading or transcription slip in the last half-line; it is
recorded here, not corrected (a one-vowel reading that scans is proposed in
`Yukti.Emend.arcsin_agnina`). -/
theorem arcsin_verse_meter :
    arcsinVerse.map (fun l => (scan l).map fun sc => morae sc.weights) =
        [some 30, some 30, some 30, some 30, some 30, some 31] ∧
      arcsinVerse.map (fun l => (scan l).map gitiHalf) =
        [some true, some true, some true, some true, some true, some false] ∧
      arcsinVerse.map (fun l => (scan l).map fun sc => (moraPrefix sc.weights).contains 12) =
        [some true, some true, some true, some true, some true, some true] ∧
      arcsinVerse.map (fun l => (scan l).map (breakAtMora 12)) =
        [some true, some true, some false, some false, some false, some false] := by
  decide +kernel

end Yukti.Chandas
