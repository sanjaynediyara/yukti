import Yukti.Numerals.Katapayadi
import Yukti.Numerals.Bhutasankhya
import Yukti.Verses.Text
import Yukti.Script.Prosody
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
* And sometimes the "error" is deliberate: the emendation would break something the author meant
  (see `vidvan_emendation_breaks_rule`).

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

/-- The quarter-line for 15°, as transmitted. -/
def fifteen : String := "madhyamaṁ viddhi dōhanam"

/-- **The 15° entry: the one-syllable correction.** The line *madhyamaṁ viddhi dōhanam* reads
889′45″15‴, one third below the nearest value 889′45″16‴. The only change of a single syllable
that gives the nearest value is the first, *ma* (5), to a consonant worth 6: *ca*, *ta* or *ṣa*.
Each such change keeps the metre exactly, but none of *cadhyamaṁ*, *tadhyamaṁ*, *ṣadhyamaṁ* is a
Sanskrit word, while *madhyamaṁ* ("the middle one") is. So a one-syllable copying slip is an
unlikely explanation of the missing third. (That none of the three is a word is a remark, not a
theorem.) -/
theorem fifteen_emendation :
    sineRowsIAST.getD 3 "" = fifteen ∧
      digitsOfIAST .last fifteen = some [5, 1, 5, 4, 9, 8, 8, 0] ∧
      singleChanges [5, 1, 5, 4, 9, 8, 8, 0] 8894516 = [(0, 6)] ∧
      withDigit 6 = [.c, .t, .ssa] ∧
      (["cadhyamaṁ viddhi dōhanam", "tadhyamaṁ viddhi dōhanam", "ṣadhyamaṁ viddhi dōhanam"].map
          ofIAST) = [some 8894516, some 8894516, some 8894516] ∧
      (["cadhyamaṁ viddhi dōhanam", "tadhyamaṁ viddhi dōhanam", "ṣadhyamaṁ viddhi dōhanam"].map
          Prosody.scan).all (· == Prosody.scan fifteen) := by
  decide +kernel

/-! ## The arcsine table -/

/-- **The arcsine table: two one-syllable corrections, one that needs two.** Three entries of the
*Laghuvivṛti*'s table are not the exact value to the nearest second (`Yukti.Arcsin.table_low`):
k = 20 (*nivṛttajaraḥ*, 286′40″, nearest 286′41″), k = 21 (*śreṣṭhakaḷatra*, 291′22″, nearest
291′23″) and k = 23 (*dhūpo'gnīnāmbu*, 300′19″, nearest 300′20″). The first two would each be
corrected by changing one syllable, the first, to a consonant worth 1 and 3 respectively; the
third cannot be corrected by any single syllable, since two digits would have to change. -/
theorem arcsin_emendations :
    arcsinRows.getD 19 "" = "nivṛttajaraḥ" ∧ arcsinRows.getD 20 "" = "śreṣṭhakaḷatra" ∧
      arcsinRows.getD 22 "" = "dhūpo'gnīnāmbu" ∧
      (digitsOfIAST .last (arcsinRows.getD 19 "")).map (singleChanges · 28641) =
        some [(0, 1)] ∧
      (digitsOfIAST .last (arcsinRows.getD 20 "")).map (singleChanges · 29123) =
        some [(0, 3)] ∧
      (digitsOfIAST .last (arcsinRows.getD 22 "")).map (singleChanges · 30020) = some [] := by
  decide +kernel

/-! ## Mādhava's π: no change of one word explains it -/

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

/-- Replacing one value in the list of word-values never gives the nearest circumference. -/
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

/-- **Mādhava's circumference: no change of one word gives the nearest value.** The verse's
number, 2 827 433 388 233, is two above the nearest whole number to the true circumference,
2 827 433 388 231. Replacing any one word of the verse by any other string never reads as that
value: a word outside the dictionary `Bhutasankhya.value` reads as nothing, and no word in it will
do, since the last two digits come from *vibudha* (33) and the dictionary, which covers 17 values,
has no word for 31. So the claim is exactly as wide as that dictionary. It rules out a one-word
copying slip among those words; it does not show what Mādhava computed, nor exclude other
histories of the text. Separately, forty terms of his series with his third correction reproduce
the transmitted number exactly (`Yukti.Madhava.forty_terms_floor`). -/
theorem madhava_no_single_word (i : Nat) (hi : i < 11) (w : String) :
    Bhutasankhya.read (madhavaPiWords.set i w) ≠ some 2827433388231 := by
  have hlen : i < madhavaPiWords.length := by simpa [madhavaPiWords] using hi
  unfold Bhutasankhya.read
  rw [mapM_set _ _ _ madhava_vals i hlen w]
  cases hw : Bhutasankhya.value w with
  | none => simp
  | some v => simpa using no_single_value i hi v (value_mem hw)

/-! ## The coefficient *vidvān*: an emendation that must not be made -/

/-- **An emendation that should not be made blindly.** The smallest sine coefficient, *vidvān*,
reads 44‴; the nearest value is 45‴, and a single syllable would give it (*vi*, worth 4, to a
consonant worth 5, as in *midvān*). But with 45 (and the other coefficients as in the verse)
Mādhava's sine rule no longer returns the radius at 90°: it misses by a third, while with 44 it is
exact. So the "error" may be deliberate; it may also be the tail of the series folded in
(`Yukti.Madhava.tail_folded`), or an ordinary slip near a rounding point. Which, Lean cannot say;
that is why an emendation is shown beside a verse and never applied to it. -/
theorem vidvan_emendation_breaks_rule :
    ofIAST "vidvān" = some 44 ∧ digitsOfIAST .last "vidvān" = some [4, 4] ∧
      singleChanges [4, 4] 45 = [(0, 5)] ∧ ofIAST "midvān" = some 45 ∧
      Madhava.sineRule 5400 = (Madhava.radius : ℚ) / 3600 ∧
      Madhava.sineRuleWith Madhava.sineCoeffsNearest 5400 =
        (Madhava.radius : ℚ) / 3600 - 1 / 3600 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    Madhava.sineRule_quadrant, Madhava.sineRule_nearest_quadrant⟩

end Yukti.Emend
