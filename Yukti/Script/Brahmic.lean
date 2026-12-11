import Yukti.Script.Token

/-!
# Reading Malayalam, Devanagari, Kannada and Telugu

Unicode lays out the scripts of India in parallel: the letter `ka` is at offset `0x15` of
each script's block (`क` U+0915, `క` U+0C15, `ಕ` U+0C95, `ക` U+0D15), and so on down
the alphabet. So one reader serves all four scripts the Kerala school's verses are copied in.

How a written syllable becomes sounds:

* a consonant letter followed by the *virāma* (Malayalam *candrakkala* `്`) is a bare
  consonant, which joins the next one in a cluster;
* a consonant letter followed by a vowel sign ends the syllable with that vowel;
* a consonant letter followed by anything else carries the inherent `a`;
* an independent vowel letter is a vowel.

Malayalam also writes bare consonants as *chillu* letters (`ൻ ർ ൽ ൾ ൺ ൿ`), either as one
character (Unicode 5.1 and later) or as consonant + virāma + zero-width joiner (older text).
Both become the same bare consonant here, which is why old and new Malayalam text decode alike
(proved for the verses in `Yukti.Verses`).
-/

namespace Yukti.Script

open Consonant

/-- The four scripts, by the start of their Unicode block. -/
inductive Script where
  | devanagari | telugu | kannada | malayalam
  deriving DecidableEq, Repr

/-- The first code point of each script's Unicode block. -/
def Script.base : Script → Nat
  | .devanagari => 0x0900
  | .telugu => 0x0C00
  | .kannada => 0x0C80
  | .malayalam => 0x0D00

/-- What a character is, for reading syllables. -/
inductive Atom where
  | cons (x : Consonant)
  | bare (x : Consonant)
  | vowelLetter
  | vowelSign
  | virama
  | skip
  deriving DecidableEq, Repr

/-- The consonants at offsets `0x15` to `0x39` of every block, in order. Offset `0x29` is the
rare alveolar `ṉ` (Tamil `ன`), read as `n`. -/
def consonantRow : List Consonant :=
  [k, kh, g, gh, nga, c, ch, j, jh, nya, tta, ttha, dda, ddha, nna, t, th, d, dh, n, n,
   p, ph, b, bh, m, y, r, rra, l, lla, zha, v, sha, ssa, s, h]

/-- Malayalam chillu letters: bare consonants written as one character. -/
def chillu : Nat → Option Consonant
  | 0x54 => some m | 0x55 => some y | 0x56 => some zha
  | 0x7A => some nna | 0x7B => some n | 0x7C => some r
  | 0x7D => some l | 0x7E => some lla | 0x7F => some k
  | _ => none

/-- Classify one character in a given script. `none` means the character is not understood,
which makes the whole reading fail. -/
def classify (sc : Script) (chr : Char) : Option Atom :=
  let u := chr.toNat
  -- characters shared by all scripts: space, punctuation (- | . ,), dandas, joiners
  if u == 0x20 || u == 0x0A || u == 0x2D || u == 0x7C || u == 0x2E || u == 0x2C || u == 0x0964
      || u == 0x0965 || u == 0x200C || u == 0x200D then some .skip
  else if u < sc.base || sc.base + 0x80 ≤ u then none
  else
    let o := u - sc.base
    if 0x15 ≤ o && o ≤ 0x39 then (consonantRow[o - 0x15]?).map Atom.cons
    else if (0x05 ≤ o && o ≤ 0x14) || o == 0x60 || o == 0x61 then some .vowelLetter
    else if o == 0x4D then some .virama
    else if sc == .malayalam && o == 0x4E then some (.bare r)   -- dot reph `ൎ`
    else if sc == .malayalam && (chillu o).isSome then (chillu o).map Atom.bare
    else if (0x3E ≤ o && o ≤ 0x4C) || (0x55 ≤ o && o ≤ 0x57) || o == 0x62 || o == 0x63 then
      some .vowelSign
    -- candrabindu, anusvāra, visarga, nukta, avagraha, native digits: no sound here
    else if o ≤ 0x03 || o == 0x3C || o == 0x3D || (0x66 ≤ o && o ≤ 0x6F) then some .skip
    else none

/-- Turn classified characters into sounds. -/
def atomsToToks : List Atom → List Tok
  | [] => []
  | .cons x :: .virama :: rest => .cons x :: atomsToToks rest
  | .cons x :: .vowelSign :: rest => .cons x :: .vowel :: atomsToToks rest
  | .cons x :: rest => .cons x :: .vowel :: atomsToToks rest
  | .bare x :: rest => .cons x :: atomsToToks rest
  | .vowelLetter :: rest => .vowel :: atomsToToks rest
  | .vowelSign :: rest => atomsToToks rest
  | .virama :: rest => atomsToToks rest
  | .skip :: rest => atomsToToks rest

/-- Read text in one of the four scripts into sounds. Characters with no sound (joiners,
spaces, anusvāra) are removed first, so they never separate a consonant from its vowel sign. -/
def brahmic (sc : Script) (s : String) : Option (List Tok) :=
  (s.toList.mapM (classify sc)).map fun atoms => atomsToToks (atoms.filter (· != .skip))

end Yukti.Script
