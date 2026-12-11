/-!
# Prosody: syllable weights from romanised Sanskrit

Sanskrit metre (*chandas*) is built from the weight of syllables. A syllable is **heavy**
(*guru*, `G`) if

* its vowel is long (`ā ī ū ṝ e ai o au`; Sanskrit `e` and `o` are always long), or
* it is followed by *anusvāra* (`ṃ`) or *visarga* (`ḥ`), or
* it is followed by two or more consonants before the next vowel (across word breaks), or
* it is the last syllable and a consonant closes it;

otherwise it is **light** (*laghu*, `L`). A light syllable counts one *mātrā* (mora), a heavy one
two.

`scan` reads romanised text (IAST or ISO 15919) into the list of weights, and records where words
end (after how many syllables), so that the word breaks some metres require can be checked.
Spaces and punctuation separate words; *avagraha* (`'`) and stray combining marks carry no sound.
Only the identity "consonant" matters for weight, never *which* consonant, so swapping one
consonant for another never changes the metre (used in `Yukti.Emend`).
-/

namespace Yukti.Prosody

/-- What a character contributes to metre. -/
inductive PTok where
  /-- a consonant (which one does not matter for weight) -/
  | cons
  /-- a vowel, long or short -/
  | vowel (long : Bool)
  /-- anusvāra or visarga -/
  | mark
  /-- a word break -/
  | gap
  deriving DecidableEq, Repr

/-- Syllable weight: light (*laghu*) or heavy (*guru*). -/
inductive W where
  | L
  | G
  deriving DecidableEq, Repr

/-- One-character sounds. `some (some t)` is a token, `some none` a character with no sound,
`none` a character we do not know. -/
def pchar : Char → Option (Option PTok)
  | 'a' | 'i' | 'u' | 'ṛ' => some (some (.vowel false))
  | 'ā' | 'ī' | 'ū' | 'ṝ' | 'e' | 'ē' | 'o' | 'ō' => some (some (.vowel true))
  | 'k' | 'g' | 'ṅ' | 'c' | 'j' | 'ñ' | 'ṭ' | 'ḍ' | 'ṇ' | 't' | 'd' | 'n' | 'p' | 'b' | 'm'
  | 'y' | 'r' | 'l' | 'v' | 'ś' | 'ṣ' | 's' | 'h' | 'ḷ' | 'ḻ' | 'ṟ' => some (some .cons)
  | 'ṃ' | 'ṁ' | 'ḥ' => some (some .mark)
  | ' ' | '-' | '|' | '.' | ',' | '\n' | '।' | '॥' => some (some .gap)
  | '\'' | '’' | '̄' | '́' | '̀' => some none
  | _ => none

/-- Read romanised Sanskrit into metrical tokens. Two-character sounds are matched first. -/
def ptoksList : List Char → Option (List PTok)
  | [] => some []
  | 'a' :: 'i' :: rest => (PTok.vowel true :: ·) <$> ptoksList rest
  | 'a' :: 'u' :: rest => (PTok.vowel true :: ·) <$> ptoksList rest
  | 'r' :: '̥' :: '̄' :: rest => (PTok.vowel true :: ·) <$> ptoksList rest
  | 'r' :: '̥' :: rest => (PTok.vowel false :: ·) <$> ptoksList rest
  | 'k' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'g' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'c' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'j' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'ṭ' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'ḍ' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 't' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'd' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'p' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | 'b' :: 'h' :: rest => (PTok.cons :: ·) <$> ptoksList rest
  | x :: rest =>
    match pchar x with
    | some (some tok) => (tok :: ·) <$> ptoksList rest
    | some none => ptoksList rest
    | none => none

/-- Metrical tokens of a string. -/
def ptoks (s : String) : Option (List PTok) := ptoksList s.toList

/-- The scansion of a line: the weight of each syllable, and the word ends, each given as the
number of syllables before the break. -/
structure Scan where
  weights : List W
  wordEnds : List Nat
  deriving DecidableEq, Repr

/-- The running state while scanning. -/
structure St where
  /-- the length of the current syllable's vowel, once a vowel has been seen -/
  cur : Option Bool := none
  /-- consonants since that vowel -/
  cons : Nat := 0
  /-- anusvāra or visarga since that vowel -/
  mark : Bool := false
  /-- finished weights, newest first -/
  ws : List W := []
  /-- vowels seen so far -/
  n : Nat := 0
  /-- word ends, newest first -/
  ends : List Nat := []

/-- Weight of a finished syllable, given what followed it before the next vowel. -/
def weightOf (long mark : Bool) (cons need : Nat) : W :=
  if long || mark || decide (need ≤ cons) then .G else .L

/-- One step of the scan. -/
def step (s : St) : PTok → St
  | .vowel lg =>
    match s.cur with
    | none => { s with cur := some lg, cons := 0, mark := false, n := s.n + 1 }
    | some l =>
      { s with ws := weightOf l s.mark s.cons 2 :: s.ws, cur := some lg, cons := 0, mark := false,
               n := s.n + 1 }
  | .cons => { s with cons := s.cons + 1 }
  | .mark => { s with mark := true }
  | .gap => if 0 < s.n then { s with ends := s.n :: s.ends } else s

/-- Finish: the last syllable is heavy if long, marked, or closed by a consonant. -/
def finish (s : St) : Scan :=
  match s.cur with
  | none => ⟨[], s.ends.reverse⟩
  | some l => ⟨(weightOf l s.mark s.cons 1 :: s.ws).reverse, s.ends.reverse⟩

/-- Scan metrical tokens. -/
def scanToks (ts : List PTok) : Scan := finish (ts.foldl step {})

/-- **Scan a line of romanised Sanskrit** into syllable weights and word ends. -/
def scan (s : String) : Option Scan := (ptoks s).map scanToks

/-- Weights written as a string of `G` and `L`, for stating results readably. -/
def pat (s : String) : List W :=
  s.toList.filterMap fun c => if c = 'G' then some .G else if c = 'L' then some .L else none

/-- Morae: a light syllable is one *mātrā*, a heavy one two. -/
def morae (ws : List W) : Nat := (ws.map fun w => match w with | .L => 1 | .G => 2).sum

/-- The running totals of morae after each syllable. -/
def moraPrefix (ws : List W) : List Nat :=
  (ws.map fun w => match w with | .L => 1 | .G => 2).foldl
    (fun acc m => acc ++ [acc.getLastD 0 + m]) []

/-- Cut a scan into consecutive quarters of `n` syllables, word ends shifted to each quarter. -/
def quarters (n : Nat) (sc : Scan) : List Scan :=
  (List.range ((sc.weights.length + n - 1) / n)).map fun q =>
    ⟨(sc.weights.drop (q * n)).take n,
     sc.wordEnds.filterMap fun e => if q * n < e ∧ e ≤ q * n + n then some (e - q * n) else none⟩

example : (scan "śrēṣṭhaṁ nāma variṣṭhānāṁ").map Scan.weights = some (pat "GGGLLGGG") := by
  decide +kernel

end Yukti.Prosody
