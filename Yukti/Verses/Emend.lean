import Yukti.Numerals.Katapayadi
import Yukti.Numerals.Bhutasankhya
import Yukti.Verses.Text
import Yukti.Script.Prosody
import Yukti.Chandas
import Yukti.Madhava.Coefficients

/-!
# Emendations: what the smallest correction would be

When a verse gives a number that is not the true value, it is tempting to "correct" the verse.
This file never does. The source text stays exactly as our source gives it; what is stated here is what
the **smallest** change would have to be, so that a reader can judge how the discrepancy arose.

* If a single syllable, swapped for another without disturbing the metre, would give the right
  value, a one-syllable copying slip is a possible explanation.
* If no such change can, that explanation is ruled out. Nothing more follows: these theorems do
  not show what an author computed, and copying can go wrong in ways a single syllable or word
  does not capture.
* And sometimes the "error" may be deliberate: the emendation would break a property the text
  has as it stands (see `vidvan_emendation_breaks_rule`).

For kaṭapayādi, a single-syllable change replaces one digit: `singleChanges ds t` lists every
(position, new digit) that turns the digits `ds` (units first) into the target `t`. Swapping one
consonant for another never changes the metre, since weight depends only on how many consonants
there are, not which (`Yukti.Prosody`).

Whether a changed word is still a Sanskrit word is a judgement for a reader, not a theorem; it is
noted in the docstrings.
-/

namespace Yukti.Emend

open Yukti.Katapayadi Yukti.Verses

/-- Every (position, new digit) that, changed alone, turns the digits `ds` into `target`. -/
def singleChanges (ds : List Nat) (target : Nat) : List (Nat × Nat) :=
  (List.range ds.length).flatMap fun i =>
    (List.range 10).filterMap fun e =>
      if e ≠ ds.getD i 0 ∧ placeValue (ds.set i e) = target then some (i, e) else none

/-- What `singleChanges` means: exactly the changes of one digit, at a position that exists, to
a different digit, that give the target. -/
theorem mem_singleChanges (ds : List Nat) (target i e : Nat) :
    (i, e) ∈ singleChanges ds target ↔
      i < ds.length ∧ e < 10 ∧ e ≠ ds.getD i 0 ∧ placeValue (ds.set i e) = target := by
  simp only [singleChanges, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', e', he', ⟨hne, hpv⟩, rfl, rfl⟩
    exact ⟨hi', he', hne, hpv⟩
  · rintro ⟨hi, he, hne, hpv⟩
    exact ⟨i, hi, e, he, ⟨hne, hpv⟩, rfl, rfl⟩

/-- All the consonants. -/
def allConsonants : List Consonant :=
  [.k, .kh, .g, .gh, .nga, .c, .ch, .j, .jh, .nya, .tta, .ttha, .dda, .ddha, .nna,
   .t, .th, .d, .dh, .n, .p, .ph, .b, .bh, .m, .y, .r, .l, .v, .sha, .ssa, .s, .h,
   .lla, .zha, .rra]

theorem mem_allConsonants (x : Consonant) : x ∈ allConsonants := by
  cases x <;> decide

/-- The consonants that stand for digit `d`. -/
def withDigit (d : Nat) : List Consonant := allConsonants.filter (·.digit = some d)

/-! ## Mādhava's R-sine of 15° -/

/-- The quarter-line for 15°, as our source prints it. -/
def fifteen : String := "madhyamaṁ viddhi dōhanam"

/-- **The 15° entry: the one-syllable correction.** The line *madhyamaṁ viddhi dōhanam* reads
889′45″15‴, one third below the nearest value 889′45″16‴. The only digit whose change gives the
nearest value is the first, 5, which would have to become 6. So the only syllable that could be
changed is the first, *ma*, and its last consonant would have to be one worth 6 (*c*, *t* or
*ṣ*): *cadhyamaṁ*, *tadhyamaṁ*, *ṣadhyamaṁ*, or with another vowel or a conjunct, *tādhyamaṁ*,
*kṣadhyamaṁ* and so on. That syllable is heavy before *dhy* whatever it becomes, so the metre is
kept. None of these is a Sanskrit word that we know of, while *madhyamaṁ* ("the middle one") is.
So a one-syllable copying slip is an unlikely explanation of the missing third. (Whether a string
is a Sanskrit word is a remark, not a theorem.) -/
theorem fifteen_emendation :
    sineRowsIAST.getD 3 "" = fifteen ∧
      digitsOfIAST .last fifteen = some [5, 1, 5, 4, 9, 8, 8, 0] ∧
      singleChanges [5, 1, 5, 4, 9, 8, 8, 0] 8894516 = [(0, 6)] ∧
      withDigit 6 = [.c, .t, .ssa] ∧
      (["cadhyamaṁ viddhi dōhanam", "tadhyamaṁ viddhi dōhanam", "ṣadhyamaṁ viddhi dōhanam",
          "tādhyamaṁ viddhi dōhanam", "kṣadhyamaṁ viddhi dōhanam"].map ofIAST) =
        [some 8894516, some 8894516, some 8894516, some 8894516, some 8894516] ∧
      (["cadhyamaṁ viddhi dōhanam", "tadhyamaṁ viddhi dōhanam", "ṣadhyamaṁ viddhi dōhanam",
          "tādhyamaṁ viddhi dōhanam", "kṣadhyamaṁ viddhi dōhanam"].map
          Prosody.scan).all (· == Prosody.scan fifteen) := by
  decide +kernel

/-! ## The arcsine table -/

/-- **The arcsine table: two one-syllable corrections, one that needs two.** Three entries of the
*Laghuvivṛti*'s table are not the exact value to the nearest second (`Yukti.Arcsin.table_low`):
k = 20 (*nivṛttajaraḥ*, 286′40″, nearest 286′41″), k = 21 (*śreṣṭhakaḷatra*, 291′22″, nearest
291′23″) and k = 23 (*dhūpo'gnīnāmbu*, 300′19″, nearest 300′20″). The first two would each be
corrected by changing one syllable, the first, to one whose last consonant is worth 1 and 3
respectively; the third cannot be corrected by any single syllable, since two digits would have
to change. But *nivṛttajaraḥ* and *śreṣṭhakaḷatra* are Sanskrit compounds (*nivṛtta* + *jarā*,
*śreṣṭha* + *kaḷatra*), while the changed forms (*kivṛtta-*, *pivṛtta-*, …; *śleṣṭha-*,
*geṣṭha-*, …) are not words that we know of, so for these two as well a one-syllable copying
slip is not a likely explanation. (A remark, not a theorem.) -/
theorem arcsin_emendations :
    arcsinRows.getD 19 "" = "nivṛttajaraḥ" ∧ arcsinRows.getD 20 "" = "śreṣṭhakaḷatra" ∧
      arcsinRows.getD 22 "" = "dhūpo'gnīnāmbu" ∧
      (digitsOfIAST .last (arcsinRows.getD 19 "")).map (singleChanges · 28641) =
        some [(0, 1)] ∧
      (digitsOfIAST .last (arcsinRows.getD 20 "")).map (singleChanges · 29123) =
        some [(0, 3)] ∧
      (digitsOfIAST .last (arcsinRows.getD 22 "")).map (singleChanges · 30020) = some [] := by
  decide +kernel

/-- The last half-line of the arcsine verse with *agninā* (short `i`) in place of *agnīnām*: a
reading proposed here. -/
def arcsinSixthProposed : String := "śreṣṭhakaḷatramamāśādhātrī dhūpo'gnināmbutilavanagaḥ"

/-- **A proposed reading for the arcsine verse's last half-line; not applied.** As quoted by
Krishnachandran (arXiv:2411.08296v1, §6.2), the sixth half-line, *śreṣṭhakaḷatramamāśādhātrī
dhūpo'gnīnāmbutilavanagaḥ*, has a long `ī` in *agnīnām* and 31 morae, one more than *gīti*
allows (`Yukti.Chandas.arcsin_verse_meter`). Read with *agninā* (short `i`), that is
*…dhūpo'gnināmbutilavanagaḥ*, the half-line is a correct *gīti* half of 30 morae by the test of
`Yukti.Chandas.gitiHalf`, with a syllable ending at the 12th mora as in the other five (though,
like the third to fifth, with no space there); and the entry *dhūpo'gnināmbu* still reads `30019`
(300′19″), since a vowel carries no digit. This is a proposal only: the printed text has the long
`ī`, we have not compared the verse with any manuscript or edition, and `arcsinVerse` is left as
printed. -/
theorem arcsin_agnina :
    arcsinVerse.getD 5 "" = "śreṣṭhakaḷatramamāśādhātrī dhūpo'gn" ++ "ī" ++ "nāmbutilavanagaḥ" ∧
      arcsinSixthProposed = "śreṣṭhakaḷatramamāśādhātrī dhūpo'gn" ++ "i" ++ "nāmbutilavanagaḥ" ∧
      (Prosody.scan arcsinSixthProposed).map (fun sc => Prosody.morae sc.weights) = some 30 ∧
      (Prosody.scan arcsinSixthProposed).map Chandas.gitiHalf = some true ∧
      (Prosody.scan arcsinSixthProposed).map
          (fun sc => (Prosody.moraPrefix sc.weights).contains 12) = some true ∧
      arcsinRows.getD 22 "" = "dhūpo'gnīnāmbu" ∧
      ofIAST "dhūpo'gnināmbu" = some 30019 ∧ ofIAST (arcsinRows.getD 22 "") = some 30019 := by
  decide +kernel

/-! ## Mādhava's π: a one-word fix would need a word for 31 -/

/-- The values of the eleven number-words of Mādhava's π verse. -/
def madhavaVals : List Nat := [33, 2, 8, 8, 3, 3, 3, 4, 27, 8, 2]

theorem madhava_vals : madhavaPiWords.mapM Bhutasankhya.value = some madhavaVals := by
  decide +kernel

/-- Every value a word in the dictionary can have. -/
def dictValues : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 27, 32, 33]

/-- No word in the dictionary has a value outside `dictValues`. -/
theorem value_mem {s : String} {v : Nat} (h : Bhutasankhya.value s = some v) :
    v ∈ dictValues := by
  unfold Bhutasankhya.value at h
  split at h <;> simp_all [dictValues]

/-- **Whatever the dictionary, only 33 → 31.** Changing one value in the list of word-values gives
the nearest circumference, `2827433388231`, exactly when the change is to the first value, that of
*vibudha*, and the new value is 31. -/
theorem single_value_fix_iff (i v : Nat) :
    Bhutasankhya.join (madhavaVals.set i v) = 2827433388231 ↔ i = 0 ∧ v = 31 := by
  have rest : Bhutasankhya.join [2, 8, 8, 3, 3, 3, 4, 27, 8, 2] = 28274333882 := by decide
  constructor
  · intro h
    cases i with
    | zero =>
      refine ⟨rfl, ?_⟩
      have h' : v + 10 ^ Bhutasankhya.width v * 28274333882 = 2827433388231 := by
        rw [← rest]; exact h
      unfold Bhutasankhya.width at h'
      split_ifs at h' <;> omega
    | succ j =>
      have h' : 33 + 100 * Bhutasankhya.join
          (([2, 8, 8, 3, 3, 3, 4, 27, 8, 2] : List Nat).set j v) = 2827433388231 := h
      omega
  · rintro ⟨rfl, rfl⟩; decide

/-- Replacing one value in the list of word-values by a value that some word in the dictionary
has (`dictValues`) never gives the nearest circumference. (The one replacement that would,
33 → 31, is not among them: `single_value_fix_iff`.) -/
theorem no_single_value :
    ∀ i < 11, ∀ v ∈ dictValues, Bhutasankhya.join (madhavaVals.set i v) ≠ 2827433388231 := by
  decide +kernel

/-- Changing one entry of a list changes the result of `mapM` in that place only. -/
lemma mapM_set {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM f = some bs →
      ∀ i < l.length, ∀ a : α, (l.set i a).mapM f = (f a).map fun b => bs.set i b
  | [], _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, bs, h, i, hi, a => by
    cases hfx : f x with
    | none => simp [List.mapM_cons, hfx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hfx, hxs] at h
      | some ys =>
        simp only [List.mapM_cons, hfx, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero => cases hfa : f a <;> simp [List.mapM_cons, hfa, hxs]
        | succ i =>
          have ih := mapM_set f xs ys hxs i (by simpa using hi) a
          cases hfa' : f a with
          | none => rw [hfa'] at ih; simp [List.mapM_cons, hfx, ih]
          | some b => rw [hfa'] at ih; simp [List.mapM_cons, hfx, ih]

/-- **Mādhava's circumference: no change of one word from the dictionary gives the nearest
value.** The verse's number, 2 827 433 388 233, is two above the nearest whole number to the true
circumference, 2 827 433 388 231. Whatever the dictionary, a one-word fix would need a word worth
31 in place of *vibudha* (33), which fills the last two places (`single_value_fix_iff`). Here,
replacing any one word of the verse by any other string never reads as that value: a word outside
the dictionary `Bhutasankhya.value` reads as nothing, and the dictionary, which covers 17 values,
has no word for 31. So the claim is exactly as wide as that dictionary. It rules out a one-for-one
copying slip among those words; it does not show what Mādhava computed, nor exclude other
histories of the text. Separately, forty terms of his series with his third correction give the
transmitted number once the final fraction is dropped (`Yukti.Madhava.forty_terms_floor`); that
is one of several term counts and roundings that reach it, not an explanation of it. -/
theorem madhava_no_single_word (i : Nat) (hi : i < 11) (w : String) :
    Bhutasankhya.read (madhavaPiWords.set i w) ≠ some 2827433388231 := by
  have hlen : i < madhavaPiWords.length := by simpa [madhavaPiWords] using hi
  unfold Bhutasankhya.read
  rw [mapM_set _ _ _ madhava_vals i hlen w]
  cases hw : Bhutasankhya.value w with
  | none => simp
  | some v => simpa using no_single_value i hi v (value_mem hw)

/-! ## The coefficient *vidvān*: an emendation that would break the rule at 90° -/

/-- **An emendation that should not be made blindly.** The smallest sine coefficient, *vidvān*,
reads 44‴; the nearest value is 45‴, and a single syllable would give it: *vi*, worth 4, to one
whose last consonant is worth 5 (*ṅ*, *ṇ*, *m* or *ś*). None of *ṅidvān*, *ṇidvān*, *midvān*,
*śidvān* is a Sanskrit word, while *vidvān* ("learned") is, so a copying slip is unlikely here too
(a remark, not a theorem). And with 45 (and the other coefficients as in the verse) Mādhava's sine
rule no longer returns the radius at 90°: it misses by a third, while with 44 it is exact. So the
"error" may be deliberate, or an ordinary slip near a rounding point (the true value is `44.54‴`).
Folding the neglected tail of the series into the last coefficient at 90°
(`Yukti.Madhava.tail_folded`, `43.84‴`) is that same 90° condition worked with unrounded
numbers, not a further explanation; folded in for the best fit over the whole quadrant instead,
the tail would also give 44 (about `43.90‴` by least squares in the arc, computed numerically, not
proved). Which it is, Lean cannot say; that is why an emendation is shown beside a verse and never
applied to it. -/
theorem vidvan_emendation_breaks_rule :
    ofIAST "vidvān" = some 44 ∧ digitsOfIAST .last "vidvān" = some [4, 4] ∧
      singleChanges [4, 4] 45 = [(0, 5)] ∧ withDigit 5 = [.nga, .nna, .m, .sha] ∧
      ["ṅidvān", "ṇidvān", "midvān", "śidvān"].map ofIAST =
        [some 45, some 45, some 45, some 45] ∧
      Madhava.sineRule 5400 = (Madhava.radius : ℚ) / 3600 ∧
      Madhava.sineRuleWith Madhava.sineCoeffsNearest 5400 =
        (Madhava.radius : ℚ) / 3600 - 1 / 3600 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    Madhava.sineRule_quadrant, Madhava.sineRule_nearest_quadrant⟩

end Yukti.Emend
