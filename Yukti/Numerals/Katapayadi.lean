import Yukti.Script.IAST
import Yukti.Script.Brahmic

/-!
# Kaṭapayādi

The rule, as Śaṅkaravarman states it in the *Sadratnamālā* (c. 1820):

> *nañāvacaś ca śūnyāni saṅkhyāḥ kaṭapayādayaḥ /
>  miśre tūpāntyahal saṅkhyā na ca cintyo halasvaraḥ*

"`na`, `ña` and the vowels are zero; the numbers are `ka`, `ṭa`, `pa`, `ya` and those after
them. In a conjunct, the last consonant is the number; a consonant without a vowel is not
counted." That the digits are read leftward is a separate, common maxim, not part of his verse:
*aṅkānāṃ vāmato gatiḥ*, "numbers go to the left" (quoted in Wikipedia, *Katapayadi system*), so
the first syllable is the units digit.

Here a consonant without a vowel is left uncounted only at the end of the text. Inside a text,
as in recitation, it joins the next vowel even across a space: in `vidvān asti` the `n` and the
following `a` make the syllable `na`.

| digit | ka-row | ṭa-row | pa-row | ya-row |
|---|---|---|---|---|
| 1 | ka | ṭa | pa | ya |
| 2 | kha | ṭha | pha | ra |
| 3 | ga | ḍa | ba | la |
| 4 | gha | ḍha | bha | va |
| 5 | ṅa | ṇa | ma | śa |
| 6 | ca | ta | | ṣa |
| 7 | cha | tha | | sa |
| 8 | ja | da | | ha |
| 9 | jha | dha | | ḷa |
| 0 | ña | na | | |

`ḷa` (ള, ळ) is **9**: in the Malayalam order of the alphabet it follows `ha` in the `ya`-row.
Mādhava's sine table confirms it. The table uses `ḷa` twice, and Lean proves that 9 is the only
digit for which both lines give the printed numbers (`Yukti.Verses.lla_is_nine`), which are the
true R-sines to the nearest third (`Yukti.Madhava.sineTable_nearest`).

`ṟa` (റ) is read as `ra` (2); `ḻa` (ഴ) has no value here and makes a reading fail. Neither
choice rests on a source: Wikipedia's table (*Katapayadi system*)
gives neither letter a value, and one Kerala chart (namboothiri.com, *Katapayaadi or
Paralpperu*) lists *zha* and a second *ra*, presumably ഴ and റ, under 0. Neither letter occurs
in the verses checked.

Some other users (the names of the Carnatic *melakarta* rāgas, for instance) do not always
take the last consonant of a conjunct, so the rule is a parameter: `Rule.last` is
Śaṅkaravarman's, `Rule.first` the alternative.
-/

namespace Yukti

namespace Consonant

/-- The kaṭapayādi digit of a consonant. -/
def digit : Consonant → Option Nat
  | k => some 1 | kh => some 2 | g => some 3 | gh => some 4 | nga => some 5
  | c => some 6 | ch => some 7 | j => some 8 | jh => some 9 | nya => some 0
  | tta => some 1 | ttha => some 2 | dda => some 3 | ddha => some 4 | nna => some 5
  | t => some 6 | th => some 7 | d => some 8 | dh => some 9 | n => some 0
  | p => some 1 | ph => some 2 | b => some 3 | bh => some 4 | m => some 5
  | y => some 1 | r => some 2 | l => some 3 | v => some 4
  | sha => some 5 | ssa => some 6 | s => some 7 | h => some 8
  | lla => some 9 | rra => some 2 | zha => none

end Consonant

namespace Katapayadi

/-- Which consonant of a conjunct carries the number. -/
inductive Rule where
  /-- Śaṅkaravarman's rule: *miśre tūpāntyahal saṅkhyā*, the last consonant. -/
  | last
  /-- The first consonant, as some names use. -/
  | first
  deriving DecidableEq, Repr

/-- Split sounds into syllables: each syllable is the cluster of consonants before a vowel.
Spaces have already been dropped, so a consonant without a vowel at the end of a word joins the
first vowel of the next word. Only consonants after the last vowel of the text are dropped. -/
def syllablesAux : List Consonant → List Tok → List (List Consonant)
  | _, [] => []
  | acc, .cons x :: rest => syllablesAux (acc ++ [x]) rest
  | acc, .vowel :: rest => acc :: syllablesAux [] rest

/-- The syllables of a stream of sounds. -/
def syllables (ts : List Tok) : List (List Consonant) := syllablesAux [] ts

/-- The digit of one syllable: zero for a bare vowel, otherwise that of the last (or first)
consonant. -/
def syllableDigitWith (dig : Consonant → Option Nat) (rule : Rule) :
    List Consonant → Option Nat
  | [] => some 0
  | x :: xs =>
    match rule with
    | .last => dig ((x :: xs).getLast (by simp))
    | .first => dig x

/-- The digit of one syllable, with the standard table. -/
def syllableDigit (rule : Rule) : List Consonant → Option Nat :=
  syllableDigitWith Consonant.digit rule

/-- The digits of a text, in the order they are written, with a given digit table. -/
def digitsWith (dig : Consonant → Option Nat) (rule : Rule) (ts : List Tok) :
    Option (List Nat) :=
  (syllables ts).mapM (syllableDigitWith dig rule)

/-- The digits of a text, in the order they are written. -/
def digits (rule : Rule) (ts : List Tok) : Option (List Nat) :=
  digitsWith Consonant.digit rule ts

/-- *Aṅkānāṃ vāmato gatiḥ*: the first digit written is the units digit. -/
def placeValue : List Nat → Nat := List.foldr (fun d acc => d + 10 * acc) 0

/-- Read a stream of sounds as a number. -/
def value (rule : Rule) (ts : List Tok) : Option Nat := (digits rule ts).map placeValue

/-- The standard table, but with `ḷa` given the digit `d` instead of 9. -/
def digitWithLla (d : Nat) (x : Consonant) : Option Nat :=
  if x = .lla then some d else x.digit

/-- Read romanised Sanskrit as a number, giving `ḷa` the digit `d`. -/
def ofIASTWithLla (d : Nat) (s : String) : Option Nat :=
  (Script.iast s).bind fun ts => (digitsWith (digitWithLla d) .last ts).map placeValue

/-- Read romanised Sanskrit as a number, by Śaṅkaravarman's rule. -/
def ofIAST (s : String) : Option Nat := (Script.iast s).bind (value .last)

/-- Read Malayalam, Devanagari, Kannada or Telugu as a number, by Śaṅkaravarman's rule. -/
def ofScript (sc : Script.Script) (s : String) : Option Nat :=
  (Script.brahmic sc s).bind (value .last)

/-- Read Malayalam script as a number. -/
def ofMalayalam (s : String) : Option Nat := ofScript .malayalam s

/-- Read Devanagari as a number. -/
def ofDevanagari (s : String) : Option Nat := ofScript .devanagari s

/-- The digits of a romanised text, as written (units first). -/
def digitsOfIAST (rule : Rule) (s : String) : Option (List Nat) :=
  (Script.iast s).bind (digits rule)

/-- Split a number written as `mmmm ss tt` (arcminutes, seconds, thirds) into thirds. -/
def sexagesimal (x : Nat) : Nat := (x / 10000) * 3600 + (x / 100 % 100) * 60 + x % 100

/-! ## The examples on the page -/

example : ofIAST "āyurārogyasaukhyam" = some 1712210 := by decide +kernel

/-- A bare consonant joins the next word's first vowel: `vidvān asti` reads as
`vi dvā na sti`, four syllables, and its final `n` is dropped only at the end of the text. -/
example : ofIAST "vidvān asti" = some 6044 ∧ ofIAST "vidvān" = some 44 := by decide +kernel

end Katapayadi

end Yukti
