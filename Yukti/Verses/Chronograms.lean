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
1 712 210, the day count on which he finished. With the usual epoch (the Kali age beginning at
Julian Day 588 465.5, midnight of 17–18 February 3102 BCE), day 1 712 210 is 28 November 1586
(Julian calendar), 8 December 1586 (Gregorian); `kaliToJulian` below does the arithmetic. Which
day a tradition counts as day 0 moves this by one.

## *Melakarta* names

Govindācārya's names for the 72 *melakarta* rāgas were chosen so that the first two syllables,
read right to left, give the rāga's number. Most follow Śaṅkaravarman's rule, but not all: some
take the *first* consonant of a conjunct, and one (*Siṃhendramadhyamam*, 57) follows neither.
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

/-- A Julian Day Number as a date `(year, month, day)` in the Julian calendar, by the
algorithm of Richards (*Mapping Time*, 1998). Years are astronomical (year 0 is 1 BCE). -/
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

/-- The *Nārāyaṇīyam*'s day count falls on 28 November 1586, Julian calendar. -/
theorem narayaniyam_date : kaliToJulian 1712210 = (1586, 11, 28) := by decide

/-- **Whish's date, one day earlier.** On the cover board of his palm-leaf copy of the
*Nārāyaṇīyam* (Royal Asiatic Society, Whish 140), C. M. Whish wrote, before 1833, that the
completion of the work "is dated 27th November 1586 O.S." (Old Style: the Julian calendar). That
is the same day count, 1 712 210, read with the first day of the Kali age counted as day 1 rather
than day 0. -/
theorem whish_date : kaliToJulian (1712210 - 1) = (1586, 11, 27) := by decide

/-- The *melakarta* number of a name: the first two syllables, read right to left. -/
def melakarta (rule : Rule) (name : String) : Option Nat :=
  (Script.iast name).bind fun ts =>
    (((syllables ts).take 2).mapM (syllableDigit rule)).map placeValue

/-- Names that follow Śaṅkaravarman's rule: *Kanakāṅgī* 1, *Ratnāṅgī* 2, *Māyāmāḷavagauḷa* 15,
*Kharaharapriyā* 22, *Harikāmbhojī* 28, *Dhīraśaṅkarābharaṇam* 29, *Mecakalyāṇī* 65,
*Rasikapriyā* 72. -/
theorem melakarta_by_rule :
    [ "kanakāṅgī", "ratnāṅgī", "māyāmāḷavagauḷa", "kharaharapriyā", "harikāmbhojī",
      "dhīraśaṅkarābharaṇam", "mecakalyāṇī", "rasikapriyā"].map (melakarta .last) =
      [some 1, some 2, some 15, some 22, some 28, some 29, some 65, some 72] := by
  decide +kernel

/-- Names whose number needs the *first* consonant of a conjunct, not the last:
*Cakravākam* is 16 (by the last consonant it would read 26), *Sūryakāntam* 17 follows the
usual rule, but *Divyamaṇi* 48, *Viśvambharī* 54 and *Citrāmbarī* 66 need the first. -/
theorem melakarta_first_consonant :
    [ "cakravākam", "divyamaṇi", "viśvambharī", "citrāmbarī"].map (melakarta .first) =
      [some 16, some 48, some 54, some 66] ∧
    [ "cakravākam", "divyamaṇi", "viśvambharī", "citrāmbarī"].map (melakarta .last) =
      [some 26, some 18, some 44, some 26] ∧
    melakarta .last "sūryakāntam" = some 17 := by
  decide +kernel

/-- *Siṃhendramadhyamam* is the 57th *melakarta*, but its first two syllables read 87 by
either rule (`si` 7, `he` 8): the name does not encode its number. -/
theorem simhendramadhyamam :
    melakarta .last "siṃhendramadhyamam" = some 87 ∧
      melakarta .first "siṃhendramadhyamam" = some 87 := by
  decide +kernel

end Yukti.Verses
