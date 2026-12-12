/-!
# Bhūtasaṅkhyā: numbers as words

In *bhūtasaṅkhyā* ("object-numbers") a digit is written as a word for something that comes in
that many: the eyes (2), the Vedas (4), the gods (33), the lunar mansions (27). Many words can
stand for the same number, which made the system easy to fit into metre. As with kaṭapayādi,
the words are read leftward (*aṅkānāṃ vāmato gatiḥ*): the first word is the lowest place.
A word may stand for a number of more than one digit (the 33 gods), and then it fills as many
places.

The dictionary here is deliberately small: the words in the verses this project checks, plus
common words whose value is not in dispute. Words used with more than one value (`loka` is 3,
7 or 14 depending on the author) are left out, so a reading of them fails rather than guesses.
Place names (*daśa*, *śata*, … *nikharva*) follow Bhāskara's *Līlāvatī* (verses 10–11), the
text Śaṅkara Vāriyar's *Kriyākramakarī* comments on.
-/

namespace Yukti.Bhutasankhya

/-- The value of a number-word, in its stem form. -/
def value : String → Option Nat
  -- 0: the void, the sky
  | "śūnya" | "kha" | "ākāśa" | "ambara" | "gagana" => some 0
  -- 1: the moon, the earth, form
  | "rūpa" | "indu" | "candra" | "śaśin" | "bhū" | "eka" => some 1
  -- 2: eyes, arms, hands, the twins
  | "netra" | "nayana" | "akṣi" | "bāhu" | "kara" | "yama" | "dvi" => some 2
  -- 3: the sacred fires, the qualities, the Rāmas
  | "agni" | "hutāśana" | "vahni" | "guṇa" | "rāma" | "tri" => some 3
  -- 4: the Vedas, the ages, the oceans
  | "veda" | "yuga" | "abdhi" | "ambudhi" | "samudra" | "sāgara" | "catur" => some 4
  -- 5: the arrows (of Kāma), the elements
  | "bāṇa" | "iṣu" | "śara" | "bhūta" | "pañca" => some 5
  -- 6: the tastes, the seasons, the limbs (of the Veda)
  | "rasa" | "ṛtu" | "aṅga" | "ṣaṭ" => some 6
  -- 7: the horses (of the sun), the sages, the notes
  | "aśva" | "muni" | "ṛṣi" | "svara" | "sapta" => some 7
  -- 8: the elephants and serpents of the eight directions, the Vasus
  | "gaja" | "vāraṇa" | "dantin" | "ahi" | "vasu" | "aṣṭa" => some 8
  -- 9: the planets, the Nandas, the numerals
  | "graha" | "nanda" | "aṅka" | "nava" => some 9
  -- larger
  | "rudra" => some 11
  | "āditya" | "arka" | "sūrya" | "ravi" => some 12
  | "manu" => some 14
  | "tithi" => some 15
  | "bha" | "nakṣatra" => some 27
  | "danta" => some 32
  | "vibudha" | "sura" | "deva" => some 33
  | _ => none

/-- The number of places a word fills: one below 10 (so `0` fills one place), two below 100,
and three otherwise. This is the number of decimal digits only below 1000; no word in the
dictionary is worth more than 33, so the cap never matters for a reading here. -/
def width (v : Nat) : Nat := if v < 10 then 1 else if v < 100 then 2 else 3

/-- Join word-values, first word lowest: `[33, 2]` is `233`. -/
def join : List Nat → Nat
  | [] => 0
  | v :: vs => v + 10 ^ width v * join vs

/-- Read a list of number-words. -/
def read (words : List String) : Option Nat := (words.mapM value).map join

/-- The place names of the *Līlāvatī*, from units (`eka`, 10⁰) to `parārdha` (10¹⁷). -/
def places : List String :=
  ["eka", "daśa", "śata", "sahasra", "ayuta", "lakṣa", "prayuta", "koṭi", "arbuda", "abja",
   "kharva", "nikharva", "mahāpadma", "śaṅku", "jaladhi", "antya", "madhya", "parārdha"]

/-- The power of ten a place name stands for. -/
def place (name : String) : Option Nat := (places.idxOf? name).map (10 ^ ·)

example : read ["vibudha", "netra"] = some 233 := by decide +kernel
example : place "nikharva" = some (10 ^ 11) := by decide +kernel

end Yukti.Bhutasankhya
