/-!
# Sounds, not letters

Kaṭapayādi and every other Kerala number code is read from *sounds*: which consonant
stands before which vowel. So every script is first read into the same stream of tokens:
a consonant, or a vowel. Anusvāra (`ṃ`, `ം`), visarga (`ḥ`, `ഃ`), spaces and punctuation
carry no sound for this purpose and are dropped.

Reading romanised Sanskrit (`Yukti.Script.IAST`) and reading Malayalam, Devanagari, Kannada or
Telugu (`Yukti.Script.Brahmic`) both end here, which is what lets Lean prove that a verse in
Malayalam script and the same verse in IAST say the same number.
-/

namespace Yukti

/-- The consonants of Sanskrit, in the order of the alphabet (*varṇamālā*), followed by the
Dravidian `ḷ` (ള), `ḻ` (ഴ) and `ṟ` (റ). The names are ASCII spellings of the IAST letters:
`nga` is `ṅ`, `nya` is `ñ`, `tta` is `ṭ`, `nna` is `ṇ`, `sha` is `ś`, `ssa` is `ṣ`. -/
inductive Consonant where
  | k | kh | g | gh | nga
  | c | ch | j | jh | nya
  | tta | ttha | dda | ddha | nna
  | t | th | d | dh | n
  | p | ph | b | bh | m
  | y | r | l | v | sha | ssa | s | h
  | lla | zha | rra
  deriving DecidableEq, Repr, Inhabited

/-- A token: a consonant, or a vowel. All vowels are alike here: only the fact that a
syllable has ended matters, not which vowel ended it. -/
inductive Tok where
  | cons (x : Consonant)
  | vowel
  deriving DecidableEq, Repr, Inhabited

namespace Consonant

/-- The IAST spelling, for display. -/
def iast : Consonant → String
  | k => "k" | kh => "kh" | g => "g" | gh => "gh" | nga => "ṅ"
  | c => "c" | ch => "ch" | j => "j" | jh => "jh" | nya => "ñ"
  | tta => "ṭ" | ttha => "ṭh" | dda => "ḍ" | ddha => "ḍh" | nna => "ṇ"
  | t => "t" | th => "th" | d => "d" | dh => "dh" | n => "n"
  | p => "p" | ph => "ph" | b => "b" | bh => "bh" | m => "m"
  | y => "y" | r => "r" | l => "l" | v => "v" | sha => "ś" | ssa => "ṣ" | s => "s" | h => "h"
  | lla => "ḷ" | zha => "ḻ" | rra => "ṟ"

end Consonant

end Yukti
