import Yukti.Script.Token

/-!
# Reading Malayalam, Devanagari, Kannada and Telugu

Unicode lays out the scripts of India in parallel: the letter `ka` is at offset `0x15` of
each script's block (`क` U+0915, `క` U+0C15, `ಕ` U+0C95, `ക` U+0D15), and so on down
the alphabet. So one reader serves all four scripts the Kerala school's verses are copied in.

How a written syllable becomes sounds:

* a consonant letter followed by the *virāma* (Malayalam *candrakkala* `്`, or one of the two
  older Malayalam viramas, the vertical bar U+0D3B and the circle U+0D3C) is a bare consonant,
  which joins the next one in a cluster;
* a consonant letter followed by a vowel sign ends the syllable with that vowel;
* a consonant letter followed by anything else carries the inherent `a`;
* an independent vowel letter is a vowel.

Malayalam also writes bare consonants as *chillu* letters (`ൻ ർ ൽ ൾ ൺ ൿ`), encoded either as
one character (Unicode 5.1 and later) or as consonant + virāma + zero-width joiner (text encoded
earlier). Both become the same bare consonant here, as does the consonant with a plain virāma,
so the three encodings read alike anywhere in a text (`malayalam_chillu_anywhere`, which also
covers the dot reph `ൎ` for `r`; `Yukti.Verses.malayalam_chillu_sounds` checks a line of the
sine table).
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
    -- the virāma; in Malayalam also the older vertical-bar and circular viramas (U+0D3B,
    -- U+0D3C), which Unicode classes as vowel killers
    else if o == 0x4D || (sc == .malayalam && (o == 0x3B || o == 0x3C)) then some .virama
    else if sc == .malayalam && o == 0x4E then some (.bare r)   -- dot reph `ൎ`
    else if sc == .malayalam && (chillu o).isSome then (chillu o).map Atom.bare
    else if (0x3E ≤ o && o ≤ 0x4C) || (0x55 ≤ o && o ≤ 0x57) || o == 0x62 || o == 0x63 then
      some .vowelSign
    -- candrabindu, anusvāra, visarga, nukta (offset 0x3C in Devanagari, Telugu and Kannada; in
    -- Malayalam it is the circular virama, above), avagraha, native digits: no sound here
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

/-- Malayalam's older viramas, the vertical bar (U+0D3B) and the circle (U+0D3C), read like the
*candrakkala*; in Devanagari the same offset, 0x3C, is the nukta and has no sound. -/
example : brahmic .malayalam "ശ\u0D3Cരേഷ\u0D3Bഠം" = brahmic .malayalam "ശ്രേഷ്ഠം" ∧
    brahmic .devanagari "क\u093C" = brahmic .devanagari "क" := by
  decide +kernel

/-! ## Chillu letters read as the consonant with *virāma* -/

/-- A bare consonant (a chillu letter) gives the same sounds as the consonant letter followed by
the *virāma*, wherever it stands. -/
theorem atomsToToks_bare (x : Consonant) (rest : List Atom) :
    ∀ pre : List Atom,
      atomsToToks (pre ++ .bare x :: rest) = atomsToToks (pre ++ .cons x :: .virama :: rest)
  | [] => rfl
  | [.cons _] => rfl
  | [.bare _] => rfl
  | [.vowelLetter] => rfl
  | [.vowelSign] => rfl
  | [.virama] => rfl
  | [.skip] => rfl
  | .cons _ :: .cons z :: tl => by
      have := atomsToToks_bare x rest (.cons z :: tl)
      simp only [List.cons_append] at this ⊢
      simp only [atomsToToks]; rw [this]
  | .cons _ :: .virama :: tl | .cons _ :: .vowelSign :: tl | .cons _ :: .bare _ :: tl
  | .cons _ :: .vowelLetter :: tl | .cons _ :: .skip :: tl | .bare _ :: tl | .vowelLetter :: tl
  | .vowelSign :: tl | .virama :: tl | .skip :: tl => by
      simp only [List.cons_append, atomsToToks]; rw [atomsToToks_bare x rest tl]

/-- In any text, a character read as the bare consonant `x` can be replaced by the letter for `x`
followed by the *virāma* without changing the reading. -/
theorem brahmic_bare (sc : Script) (s t : String) (ch c₁ c₂ : Char) (x : Consonant)
    (h : classify sc ch = some (.bare x)) (h₁ : classify sc c₁ = some (.cons x))
    (h₂ : classify sc c₂ = some .virama) :
    brahmic sc (s ++ .singleton ch ++ t) =
      brahmic sc (s ++ .singleton c₁ ++ .singleton c₂ ++ t) := by
  unfold brahmic
  simp only [String.toList_append, String.toList_singleton, List.append_assoc, List.cons_append]
  rw [List.mapM_append, List.mapM_append]
  cases s.toList.mapM (classify sc) <;> cases ht : t.toList.mapM (classify sc) <;>
    simp [List.mapM_cons, h, h₁, h₂, ht, List.filter_append, atomsToToks_bare]

/-- In any text, a character with no sound (a joiner, a space) can be removed without changing
the reading. -/
theorem brahmic_skip (sc : Script) (s t : String) (ch : Char) (h : classify sc ch = some .skip) :
    brahmic sc (s ++ .singleton ch ++ t) = brahmic sc (s ++ t) := by
  unfold brahmic
  simp only [String.toList_append, String.toList_singleton, List.append_assoc, List.cons_append]
  rw [List.mapM_append, List.mapM_append]
  cases s.toList.mapM (classify sc) <;> cases ht : t.toList.mapM (classify sc) <;>
    simp [List.mapM_cons, h, ht, List.filter_append]

/-- The Malayalam letters read as bare consonants, each with the consonant letter it stands
for: the nine chillu letters, and the dot reph `ൎ` for `r`. -/
def malayalamBare : List (Char × Char × Consonant) :=
  [('ൺ', 'ണ', nna), ('ൻ', 'ന', n), ('ർ', 'ര', r), ('ൽ', 'ല', l), ('ൾ', 'ള', lla),
   ('ൿ', 'ക', k), ('ൔ', 'മ', m), ('ൕ', 'യ', y), ('ൖ', 'ഴ', zha), ('ൎ', 'ര', r)]

/-- Each letter of `malayalamBare` is read as the bare consonant, and its consonant letter as
that consonant. -/
theorem malayalamBare_classify : ∀ p ∈ malayalamBare,
    classify .malayalam p.1 = some (.bare p.2.2) ∧
      classify .malayalam p.2.1 = some (.cons p.2.2) := by
  decide

/-- **The three encodings of a chillu read alike, anywhere.** In any Malayalam text `s … t`, a
chillu letter (or the dot reph) written as one character reads as the same sounds as the
consonant with *candrakkala* (`്`), and as the consonant with *candrakkala* and a zero-width
joiner (U+200D). -/
theorem malayalam_chillu_anywhere (s t : String) : ∀ p ∈ malayalamBare,
    brahmic .malayalam (s ++ .singleton p.1 ++ t) =
        brahmic .malayalam (s ++ .singleton p.2.1 ++ .singleton '്' ++ t) ∧
      brahmic .malayalam (s ++ .singleton p.1 ++ t) =
        brahmic .malayalam
          (s ++ .singleton p.2.1 ++ .singleton '്' ++ .singleton '\u200D' ++ t) := by
  intro p hp
  have hv : classify .malayalam '്' = some .virama := by decide
  have hj : classify .malayalam '\u200D' = some .skip := by decide
  have hb := brahmic_bare .malayalam s t _ _ _ _ (malayalamBare_classify p hp).1
    (malayalamBare_classify p hp).2 hv
  exact ⟨hb, hb.trans (brahmic_skip _ _ _ _ hj).symm⟩

end Yukti.Script
