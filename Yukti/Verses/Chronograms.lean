import Yukti.Numerals.Katapayadi
import Yukti.Verses.Text

/-!
# Dates and names in kaṭapayādi

Kaṭapayādi was not only for astronomy. Kerala poets closed a work with a phrase that is both a
blessing and a date (a *kalidina*, the count of days since the start of the Kali age), and the
72 *melakarta* rāgas of Carnatic music carry their number in the first two syllables of their
names.

## The *Nārāyaṇīyam*

Mēlpattūr Nārāyaṇa Bhaṭṭatiri ends his *Nārāyaṇīyam*, sung at Guruvāyūr, with
*āyurārogyasaukhyam*: "long life, health and happiness". Read as a number it is
1 712 210, the day count on which he finished. The count runs from the start of the Kali age,
Friday 18 February 3102 BCE (Julian Day 588 466); what the number alone does not say is whether
that first day is day 0 or day 1. Counted from day 0 it is Monday 28 November 1586 (Julian
calendar); counted from day 1, Sunday 27 November 1586 (`narayaniyam_weekdays`). An astronomer's
day count (*ahargaṇa*) gives the days elapsed since the epoch, which makes the epoch day 0, and
Michio Yano, converting this count, gets 28 November 1586 (Julian), a Monday (INDOLOGY list,
28 March 2014, <https://list.indology.info/pipermail/indology/2014-March/039179.html>). Kerala
tradition keeps the completion on 28 Vṛścikam 762 of the Malayalam era, and C. Krishnan
Namboodiri, deriving that date from the same count, calls the day a Sunday; a note on the cover of
C. M. Whish's manuscript gives 27 November. Both agree with the day-1 count, but how Whish's date
was reckoned is not recorded (it may simply be the traditional date), and we have not made an
independent conversion of 28 Vṛścikam 762.

## *Melakarta* names

Govindācārya's names for the 72 *melakarta* rāgas were chosen so that the first two syllables,
read right to left, give the rāga's number. Where the first two syllables hold a conjunct, the
names go both ways: some take its last consonant, as in the rule Śaṅkaravarman states
(`melakarta_by_rule`), others its first (`melakarta_first_consonant`). For three of the
last-consonant names the conjunct is only a nasal written before a stop; written with anusvāra
instead, they read the same by either rule (`melakarta_nasal_anusvara`). Some names, as spelled
here in IAST, give a wrong number by either rule. *Siṃhendramadhyamam* (57) reads 87; it gives 57
once its anusvāra is sounded as `m`, as *simha* by the first-consonant rule or, respelt *sihma* as
Wikipedia's *Katapayadi system* suggests, by the last (`simhendramadhyamam`). *Ṛṣabhapriyā* (62)
reads 60, since `ṛ` is a vowel, and 62 when `ṛ` is written `ri`, as in the usual spelling
*Rishabhapriya*. *Naṭabhairavī* (20) reads 10, *Nāṭakapriyā*'s number, and would give 20 only
with `ṭha` for `ṭa`, a spelling we have no source for (`melakarta_by_neither`). We have not
checked all 72 names by theorem.
-/

namespace Yukti.Verses

open Yukti.Katapayadi

/-- The last words of the *Nārāyaṇīyam*, in romanisation, Devanagari and Malayalam script,
give the day count 1 712 210. -/
theorem narayaniyam_day :
    ofIAST narayaniyamIAST = some 1712210 ∧
      ofDevanagari narayaniyamDevanagari = some 1712210 ∧
      ofMalayalam narayaniyamMalayalam = some 1712210 := by
  decide +kernel

/-- Julian Day Number of Kali day `d`, taking day 0 to be the civil day that begins at the
epoch JD 588465.5. -/
def kaliToJDN (d : Nat) : Nat := 588466 + d

/-- A Julian Day Number as a date `(year, month, day)` in the Julian calendar, by the integer
algorithm in C. Tøndering's *Calendar FAQ*. E. G. Richards (*Mapping Time*, 1998) gives the same
conversion with other constants (his epoch is 84 Julian years later). Years are astronomical
(year 0 is 1 BCE). -/
def jdnToJulian (J : Nat) : Int × Nat × Nat :=
  let c := J + 32082
  let d := (4 * c + 3) / 1461
  let e := c - 1461 * d / 4
  let m := (5 * e + 2) / 153
  ((d : Int) - 4800 + (m / 10 : Nat), m + 3 - 12 * (m / 10), e - (153 * m + 2) / 5 + 1)

/-- The date of a Kali day in the Julian calendar. -/
def kaliToJulian (d : Nat) : Int × Nat × Nat := jdnToJulian (kaliToJDN d)

/-- Kali day 0 is 18 February 3102 BCE (astronomical year −3101), Julian calendar. -/
theorem kali_epoch : kaliToJulian 0 = (-3101, 2, 18) := by decide

/-- Counted from day 0, the *Nārāyaṇīyam*'s day count falls on 28 November 1586, Julian
calendar. -/
theorem narayaniyam_date : kaliToJulian 1712210 = (1586, 11, 28) := by decide

/-- **Counted from day 1, the 27th.** If the first day of the Kali age is day 1, the count falls
one day earlier, on 27 November 1586: the date in an English note on the cover board of
C. M. Whish's palm-leaf copy of the *Nārāyaṇīyam* (Royal Asiatic Society, Whish MS 142), "is dated
27th November 1586 O.S.". We take the note to be Whish's own, so written by 1833; our reading of
it has not been checked by a second reader. How the date was computed is not recorded; this shows
only what the day-1 count gives. The usual astronomical reckoning, days elapsed since the epoch,
gives the day-0 date (`narayaniyam_date`); the note may simply give the traditional date of
completion, 28 Vṛścikam 762, rather than a conversion of the count. -/
theorem whish_date : kaliToJulian (1712210 - 1) = (1586, 11, 27) := by decide

/-- The day of the week of a Julian Day number, `0` for Sunday. -/
def weekday (jdn : Nat) : Nat := (jdn + 1) % 7

/-- **The weekdays.** The Kali age began on a Friday. Counted from day 0, the *Nārāyaṇīyam*'s day
falls on a Monday; counted from day 1, on a Sunday, the weekday Namboodiri gives for it. -/
theorem narayaniyam_weekdays :
    weekday (kaliToJDN 0) = 5 ∧ weekday (kaliToJDN 1712210) = 1 ∧
      weekday (kaliToJDN (1712210 - 1)) = 0 := by decide

/-- The *melakarta* number of a name: the first two syllables, read right to left. -/
def melakarta (rule : Rule) (name : String) : Option Nat :=
  (Script.iast name).bind fun ts =>
    (((syllables ts).take 2).mapM (syllableDigit rule)).map placeValue

/-- Names that need the *last* consonant of a conjunct, as in the rule Śaṅkaravarman states:
*Ratnāṅgī* 2, *Sūryakāntam* 17, *Jhaṅkāradhvani* 19, *Gāṅgeyabhūṣaṇī* 33, *Ṣaḍvidhamārgiṇī* 46,
*Dharmavatī* 59 and *Kāntāmaṇi* 61. Each has a conjunct in its second syllable, and the first
consonant would give another number (62, 27, 59, 53, 36, 29, 1). In *Jhaṅkāradhvani*,
*Gāṅgeyabhūṣaṇī* and *Kāntāmaṇi*, though, the conjunct is a nasal before a stop, which may as well
be written with anusvāra; so written they read the same by either rule
(`melakarta_nasal_anusvara`). Only *Ratnāṅgī*, *Sūryakāntam*, *Ṣaḍvidhamārgiṇī* and *Dharmavatī*
need the last consonant whichever way the nasal is written. Names with no conjunct in their
first two syllables, such as *Kanakāṅgī* 1, *Māyāmāḷavagauḷa* 15, *Kharaharapriyā* 22,
*Harikāmbhojī* 28, *Dhīraśaṅkarābharaṇam* 29, *Mecakalyāṇī* 65 and *Rasikapriyā* 72, read the
same by either rule. -/
theorem melakarta_by_rule :
    [ "ratnāṅgī", "sūryakāntam", "jhaṅkāradhvani", "gāṅgeyabhūṣaṇī", "ṣaḍvidhamārgiṇī",
      "dharmavatī", "kāntāmaṇi"].map (melakarta .last) =
      [some 2, some 17, some 19, some 33, some 46, some 59, some 61] ∧
    [ "ratnāṅgī", "sūryakāntam", "jhaṅkāradhvani", "gāṅgeyabhūṣaṇī", "ṣaḍvidhamārgiṇī",
      "dharmavatī", "kāntāmaṇi"].map (melakarta .first) =
      [some 62, some 27, some 59, some 53, some 36, some 29, some 1] ∧
    [ "kanakāṅgī", "māyāmāḷavagauḷa", "kharaharapriyā", "harikāmbhojī",
      "dhīraśaṅkarābharaṇam", "mecakalyāṇī", "rasikapriyā"].map (melakarta .last) =
      [some 1, some 15, some 22, some 28, some 29, some 65, some 72] ∧
    [ "kanakāṅgī", "māyāmāḷavagauḷa", "kharaharapriyā", "harikāmbhojī",
      "dhīraśaṅkarābharaṇam", "mecakalyāṇī", "rasikapriyā"].map (melakarta .first) =
      [some 1, some 15, some 22, some 28, some 29, some 65, some 72] := by
  decide +kernel

/-- *Jhaṃkāradhvani* 19, *Gāṃgeyabhūṣaṇī* 33 and *Kāṃtāmaṇi* 61, with the nasal before the stop
written as anusvāra (which this library's readers pass over), read the same by either rule. So
these three do not tell the two rules apart. -/
theorem melakarta_nasal_anusvara :
    ["jhaṃkāradhvani", "gāṃgeyabhūṣaṇī", "kāṃtāmaṇi"].map (melakarta .last) =
        [some 19, some 33, some 61] ∧
      ["jhaṃkāradhvani", "gāṃgeyabhūṣaṇī", "kāṃtāmaṇi"].map (melakarta .first) =
        [some 19, some 33, some 61] := by
  decide +kernel

/-- Names whose number needs the *first* consonant of a conjunct, not the last: *Cakravākam* 16
(by the last consonant it would read 26), *Divyamaṇi* 48 (18), *Viśvambharī* 54 (44),
*Śyāmalāṅgī* 55 (51), *Citrāmbarī* 66 (26) and *Jyotisvarūpiṇī* 68 (61). In *Śyāmalāṅgī* and
*Jyotisvarūpiṇī* the conjunct is in the first syllable. -/
theorem melakarta_first_consonant :
    [ "cakravākam", "divyamaṇi", "viśvambharī", "śyāmalāṅgī", "citrāmbarī",
      "jyotisvarūpiṇī"].map (melakarta .first) =
      [some 16, some 48, some 54, some 55, some 66, some 68] ∧
    [ "cakravākam", "divyamaṇi", "viśvambharī", "śyāmalāṅgī", "citrāmbarī",
      "jyotisvarūpiṇī"].map (melakarta .last) =
      [some 26, some 18, some 44, some 51, some 26, some 61] := by
  decide +kernel

/-- *Siṃhendramadhyamam* is the 57th *melakarta*. Read with the anusvāra dropped, as this
library's readers do, its first two syllables give 87 by either rule (`si` 7, `he` 8). With the
anusvāra sounded as `m` it gives 57 two ways: spelt *simha* (Malayalam സിംഹ), the second syllable
is the conjunct `mha` and the first-consonant rule gives 57 (`sa` 7, `ma` 5); respelt *sihma*, as
Wikipedia's *Katapayadi system* suggests (comparing the `hm` of *brāhmaṇa*), the last-consonant
rule gives it. -/
theorem simhendramadhyamam :
    melakarta .last "siṃhendramadhyamam" = some 87 ∧
      melakarta .first "siṃhendramadhyamam" = some 87 ∧
      melakarta .first "simhendramadhyamam" = some 57 ∧
      melakarta .last "sihmendramadhyamam" = some 57 := by
  decide +kernel

/-- Two more names that give a wrong number by either rule as spelled in IAST. *Ṛṣabhapriyā*,
the 62nd, reads 60 (`ṛ` is a vowel, worth 0); as *riṣabhapriyā*, with the `ri` of the usual
spelling *Rishabhapriya*, it reads 62. *Naṭabhairavī*, the 20th, reads 10 (`na` 0, `ṭa` 1), the
number of *Nāṭakapriyā*; it would read 20 only with `ṭha` (2) for `ṭa`. -/
theorem melakarta_by_neither :
    melakarta .last "ṛṣabhapriyā" = some 60 ∧ melakarta .first "ṛṣabhapriyā" = some 60 ∧
      melakarta .last "riṣabhapriyā" = some 62 ∧
      melakarta .last "naṭabhairavī" = some 10 ∧ melakarta .first "naṭabhairavī" = some 10 ∧
      melakarta .last "naṭhabhairavī" = some 20 := by
  decide +kernel

end Yukti.Verses
