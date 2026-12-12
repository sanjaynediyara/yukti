import Yukti.Script.Token

/-!
# Reading romanised Sanskrit (IAST and ISO 15919)

`iast` turns romanised text such as `śrēṣṭhaṁ nāma variṣṭhānāṁ` into a stream of
consonants and vowels. It accepts both common romanisations:

* IAST: `e o ṃ ṛ`;
* ISO 15919, as used by Wikipedia for Mādhava's verses: `ē ō ṁ r̥`.

Where the two differ over the *l*-sounds, the reader follows ISO 15919, as the verses here are
printed: `ḷ` is the consonant ळ/ള (`lla`, worth 9) and `ḻ` is ഴ (`zha`, which has no kaṭapayādi
value). So IAST's vocalic `ḷ` (ऌ, as in *kḷpta*) is read as a consonant, which loses a syllable
and gives a different number; and IAST's `ḻ` for ळ is read as ഴ, so a number reading of it fails.
Write ळ/ള as `ḷ`.

Aspirates (`kh`, `ṭh`, `bh`, …) and diphthongs (`ai`, `au`) are single sounds. Anusvāra,
visarga, spaces and punctuation are dropped. Any character not listed here makes the
reading fail (`none`), so a typo cannot silently become a different number.

Text is expected in Unicode NFC (precomposed letters). Besides the ring of ISO 15919's `r̥`,
which has no precomposed form, the one combining mark accepted is the macron (U+0304), which
only lengthens a vowel: `ē` written as `e` + U+0304 still reads as a vowel. Any other decomposed
diacritic makes the reading fail; `ś` written as `s` + U+0301, for instance, is refused rather
than read as `s`. (The website's decoder normalises what is typed to NFC before reading it.)
-/

namespace Yukti.Script

open Consonant

/-- Characters that stand for one sound by themselves. `some (some t)` is a token,
`some none` is a character with no sound (anusvāra, visarga, space, punctuation),
`none` is a character we do not know. -/
def iastChar : Char → Option (Option Tok)
  -- vowels
  | 'a' | 'ā' | 'i' | 'ī' | 'u' | 'ū' | 'e' | 'ē' | 'o' | 'ō' | 'ṛ' | 'ṝ' => some (some .vowel)
  -- consonants
  | 'k' => some (some (.cons k)) | 'g' => some (some (.cons g)) | 'ṅ' => some (some (.cons nga))
  | 'c' => some (some (.cons c)) | 'j' => some (some (.cons j)) | 'ñ' => some (some (.cons nya))
  | 'ṭ' => some (some (.cons tta)) | 'ḍ' => some (some (.cons dda)) | 'ṇ' => some (some (.cons nna))
  | 't' => some (some (.cons t)) | 'd' => some (some (.cons d)) | 'n' => some (some (.cons n))
  | 'p' => some (some (.cons p)) | 'b' => some (some (.cons b)) | 'm' => some (some (.cons m))
  | 'y' => some (some (.cons y)) | 'r' => some (some (.cons r)) | 'l' => some (some (.cons l))
  | 'v' => some (some (.cons v)) | 'ś' => some (some (.cons sha)) | 'ṣ' => some (some (.cons ssa))
  | 's' => some (some (.cons s)) | 'h' => some (some (.cons h))
  | 'ḷ' => some (some (.cons lla)) | 'ḻ' => some (some (.cons zha)) | 'ṟ' => some (some (.cons rra))
  -- no sound: anusvāra, visarga, separators, the combining macron (U+0304)
  | 'ṃ' | 'ṁ' | 'ḥ' | ' ' | '-' | '|' | '.' | ',' | '\n' | '\'' | '’' | '।' | '॥'
  | '\u0304' => some none
  | _ => none

/-- Read romanised Sanskrit into tokens. Two-character sounds are matched first. -/
def iastList : List Char → Option (List Tok)
  | [] => some []
  -- diphthongs are one vowel
  | 'a' :: 'i' :: rest => (Tok.vowel :: ·) <$> iastList rest
  | 'a' :: 'u' :: rest => (Tok.vowel :: ·) <$> iastList rest
  -- ISO 15919 vocalic r: r̥, r̥̄
  | 'r' :: '̥' :: '̄' :: rest => (Tok.vowel :: ·) <$> iastList rest
  | 'r' :: '̥' :: rest => (Tok.vowel :: ·) <$> iastList rest
  -- aspirated stops are one consonant
  | 'k' :: 'h' :: rest => (Tok.cons kh :: ·) <$> iastList rest
  | 'g' :: 'h' :: rest => (Tok.cons gh :: ·) <$> iastList rest
  | 'c' :: 'h' :: rest => (Tok.cons ch :: ·) <$> iastList rest
  | 'j' :: 'h' :: rest => (Tok.cons jh :: ·) <$> iastList rest
  | 'ṭ' :: 'h' :: rest => (Tok.cons ttha :: ·) <$> iastList rest
  | 'ḍ' :: 'h' :: rest => (Tok.cons ddha :: ·) <$> iastList rest
  | 't' :: 'h' :: rest => (Tok.cons th :: ·) <$> iastList rest
  | 'd' :: 'h' :: rest => (Tok.cons dh :: ·) <$> iastList rest
  | 'p' :: 'h' :: rest => (Tok.cons ph :: ·) <$> iastList rest
  | 'b' :: 'h' :: rest => (Tok.cons bh :: ·) <$> iastList rest
  | x :: rest =>
    match iastChar x with
    | some (some tok) => (tok :: ·) <$> iastList rest
    | some none => iastList rest
    | none => none

/-- Read a romanised string. -/
def iast (s : String) : Option (List Tok) := iastList s.toList

/-- A decomposed macron is accepted: `e` + U+0304 reads as `ē`. -/
example : iast "e\u0304ka" = iast "ēka" := by decide +kernel

/-- Any other decomposed diacritic is refused: `ś` written as `s` + U+0301 is not read as `s`. -/
example : iast "s\u0301rī" = none ∧ iast "śrī" ≠ none := by decide +kernel

end Yukti.Script
