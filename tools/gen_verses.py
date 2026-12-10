"""Generate Yukti/Verses/*.lean from the verse texts below.

The texts are copied from the sources named beside them. Devanagari is the source text;
Malayalam is produced from it mechanically (the two Unicode blocks are laid out in parallel,
U+09xx -> U+0Dxx), and Lean proves that IAST, Devanagari and Malayalam all decode alike.
Run from the repository root:  python3 tools/gen_verses.py
"""
import unicodedata, pathlib

def nfc(s): return unicodedata.normalize("NFC", s)

def to_malayalam(dev):
    out = []
    for ch in dev:
        u = ord(ch)
        if 0x0900 <= u <= 0x097F and u not in (0x0964, 0x0965):
            out.append(chr(u + 0x400))
        else:
            out.append(ch)
    return "".join(out)

# Madhava's sine table: (IAST as in ISO 15919, Devanagari), one entry per quarter-verse.
# Source: Wikipedia, "Madhava's sine table", following C. K. Raju, Cultural Foundations of
# Mathematics (2007); the table is preserved in Nilakantha's Aryabhatiyabhasya and in
# Sankara Variyar's Yuktidipika.
SINE_ROWS = [
 ("śrēṣṭhaṁ nāma variṣṭhānāṁ", "श्रेष्ठं नाम वरिष्ठानां"),
 ("himādrirvēdabhāvanaḥ", "हिमाद्रिर्वेदभावनः"),
 ("tapanō bhānusūktajñō", "तपनो भानुसूक्तज्ञो"),
 ("madhyamaṁ viddhi dōhanam", "मध्यमं विद्धि दोहनम्"),
 ("dhigājyō nāśanaṁ kaṣṭaṁ", "धिगाज्यो नाशनं कष्टं"),
 ("channabhōgāśayāmbikā", "छन्नभोगाशयाम्बिका"),
 ("mr̥gāhārō narēśōyaṁ", "मृगाहारो नरेशोयं"),
 ("vīrō raṇajayōtsukaḥ", "वीरो रणजयोत्सुकः"),
 ("mūlaṁ viśuddhaṁ nāḷasya", "मूलं विशुद्धं नाळस्य"),
 ("gānēṣu viraḷā narāḥ", "गानेषु विरळा नराः"),
 ("aśuddhiguptā cōraśrīḥ", "अशुद्धिगुप्ता चोरश्रीः"),
 ("śaṅkukarṇō nagēśvaraḥ", "शङ्कुकर्णो नगेश्वरः"),
 ("tanujō garbhajō mitraṁ", "तनुजो गर्भजो मित्रं"),
 ("śrīmānatra sukhī sakhē", "श्रीमानत्र सुखी सखे"),
 ("śaśī rātrau himāhārau", "शशी रात्रौ हिमाहारौ"),
 ("vēgajñaḥ pathi sindhuraḥ", "वेगज्ञः पथि सिन्धुरः"),
 ("chāyā layō gajō nīlō", "छाया लयो गजो नीलो"),
 ("nirmalō nāsti satkulē", "निर्मलो नास्ति सत्कुले"),
 ("rātrau darpaṇamabhrāṅgaṁ", "रात्रौ दर्पणमभ्राङ्गं"),
 ("nāgastuṅganakhō balī", "नागस्तुङ्गनखो बली"),
 ("dhīrō yuvā kathālōlaḥ", "धीरो युवा कथालोलः"),
 ("pūjyō nārījanairbhagaḥ", "पूज्यो नारीजनैर्भगः"),
 ("kanyāgārē nāgavallī", "कन्यागारे नागवल्ली"),
 ("dēvō viśvasthalī bhr̥guḥ", "देवो विश्वस्थली भृगुः"),
]
# The decoded values, mmmm ss tt (arcminutes, seconds, thirds), as printed in the source.
SINE_RAW = [2245022, 4484258, 6704016, 8894515, 11050139, 13153407, 15202835, 17185224,
            19095435, 20924603, 22663950, 24305115, 25843806, 27272052, 28582255, 29771034,
            30831317, 31760350, 32551822, 33203630, 33714129, 34082011, 34302311, 34374448]

# The coefficient verses (Wikipedia, "Madhava series"; Yuktidipika on Tantrasangraha 2.437-2.443).
SINE_COEFF_WORDS = ["vidvān", "tunnabala", "kavīśanicaya", "sarvārthaśīlasthiro", "nirviddhāṅganarendraruṅ"]
COS_COEFF_WORDS = ["stena", "strīpiśuna", "sugandhinaganud", "bhadrāṅgabhavyāsana", "mīnāṅgonarasiṃha", "unadhanakṛdbhureva"]


# Other numbers in verse.
# Madhava's circumference (bhutasankhya), quoted in Sankara Variyar's Kriyakramakari; word list as
# in V. N. Krishnachandran, arXiv:2405.11144 (2024).
MADHAVA_PI_VERSE = ["vibudhanetragajāhihutāśanatriguṇavedabhavāraṇabāhavaḥ",
                    "navanikharvamite vṛtivistare paridhimānam idaṃ jagadur budhāḥ"]
MADHAVA_PI_WORDS = ["vibudha", "netra", "gaja", "ahi", "hutāśana", "tri", "guṇa", "veda", "bha",
                    "vāraṇa", "bāhu"]
# Karanapaddhati (Putumana Somayaji): diameter and circumference (Wikipedia, "Katapayadi system").
KARANA_DIAMETER = "anūnanūnnānananunnanityai"
KARANA_CIRCUMFERENCE = "caṇḍāṃśucandrādhamakuṃbhipālair"
# Sadratnamala 4.2 (Sankaravarman, 1823): circumference for diameter 10^17
SADRATNA_IAST = "bhadrāmbudhisiddhajanmagaṇitaśraddhā sma yad bhūpagīḥ"
SADRATNA_DEV = "भद्राम्बुधिसिद्धजन्मगणितश्रद्धा स्म यद् भूपगीः"
# Narayaniyam (Melpathur Narayana Bhattathiri), last words: Kali day count of completion.
NARAYANIYAM_IAST = "āyurārogyasaukhyam"
NARAYANIYAM_DEV = "आयुरारोग्यसौख्यम्"

# Laghuvivrti (Sankara Variyar) on Tantrasangraha 2: lookup table for small arcs. For k = 1..24, the
# jya (in arcminutes and seconds, kaṭapayadi, mmm ss) of the arc that exceeds its jya by k seconds.
# Verse as quoted (IAST) in V. N. Krishnachandran, arXiv:2411.08296 (2024), section 6.2; split into
# the 24 numbers as the reading requires ("dhūpo'gnīnāmbu" | "tilavanagaḥ").
ARCSIN_VERSE = ["lavaṇaṃ nindyaṃ kapilā gopī cararāśayastavārthitayā",
                "laghunoddiṣṭo rājñaḥ praḷayo dhāmnāṃ trinetra narakapuram",
                "savadhūṭīndro jalasūradrīhimavān gurustriśaṅkuvaraḥ",
                "varado vajrī tilabhūrmeruḥ kālena tatra nṛpaticaraḥ",
                "tilakaṃ sāndraṃ dhāvatisarit na me kuñjaro nivṛttajaraḥ",
                "śreṣṭhakaḷatramamāśādhātrī dhūpo'gnīnāmbutilavanagaḥ"]
ARCSIN_ROWS = ["lavaṇaṃ nindyaṃ", "kapilā gopī", "cararāśaya", "stavārthitayā", "laghunoddiṣṭo",
               "rājñaḥ praḷayo", "dhāmnāṃ trinetra", "narakapuram", "savadhūṭīndro", "jalasūradrī",
               "himavān guru", "striśaṅkuvaraḥ", "varado vajrī", "tilabhūrmeruḥ", "kālena tatra",
               "nṛpaticaraḥ", "tilakaṃ sāndraṃ", "dhāvatisarit", "na me kuñjaro", "nivṛttajaraḥ",
               "śreṣṭhakaḷatra", "mamāśādhātrī", "dhūpo'gnīnāmbu", "tilavanagaḥ"]
# The jya values as printed in Krishnachandran's Table 1 (mmm ss), for comparison.
ARCSIN_PRINTED = [10543, 13311, 15226, 16746, 18043, 19202, 20208, 21120, 21947, 22738, 23458, 24152,
                  24824, 25436, 26031, 26610, 27136, 27648, 28150, 28640, 29122, 29555, 30018, 30436]

# --- Malayalam in modern spelling, and transliteration from IAST --------------------------------
VIRAMA = "്"
CHILLU = {"ണ": "ൺ", "ന": "ൻ", "ര": "ർ", "ല": "ൽ", "ള": "ൾ", "ക": "ൿ"}
ML_CONS = set(chr(c) for c in range(0x0D15, 0x0D3A))

def modern_malayalam(t):
    """Modern Malayalam spelling of Sanskrit in Malayalam script: ര് before a consonant is ർ;
    a word-final മ് is ം and a word-final ന് ണ് ര് ല് ള് ക് is the chillu letter; the old ൌ is ൗ.
    None of this changes a sound, and Lean proves none of it changes a number."""
    t = t.replace("ൌ", "ൗ")
    out, i, n = [], 0, len(t)
    while i < n:
        c = t[i]
        if c in ML_CONS and i + 1 < n and t[i + 1] == VIRAMA:
            nxt = t[i + 2] if i + 2 < n else ""
            final = nxt == "" or not ("ഀ" <= nxt <= "ൿ")
            if c == "ര" and nxt in ML_CONS:
                out.append("ർ"); i += 2; continue
            if final and c == "മ":
                out.append("ം"); i += 2; continue
            if final and c in CHILLU:
                out.append(CHILLU[c]); i += 2; continue
        out.append(c); i += 1
    t = "".join(out)
    # modern Malayalam writes the nasal before ga and ba as anusvāra: അംഗ, അംബ (not അങ്ഗ, അമ്ബ)
    return t.replace("ങ്ഗ", "ംഗ").replace("മ്ബ", "ംബ")

IAST_CONS = {"kh": "ഖ", "gh": "ഘ", "ch": "ഛ", "jh": "ഝ", "ṭh": "ഠ", "ḍh": "ഢ", "th": "ഥ", "dh": "ധ",
             "ph": "ഫ", "bh": "ഭ", "k": "ക", "g": "ഗ", "ṅ": "ങ", "c": "ച", "j": "ജ", "ñ": "ഞ",
             "ṭ": "ട", "ḍ": "ഡ", "ṇ": "ണ", "t": "ത", "d": "ദ", "n": "ന", "p": "പ", "b": "ബ",
             "m": "മ", "y": "യ", "r": "ര", "l": "ല", "v": "വ", "ś": "ശ", "ṣ": "ഷ", "s": "സ",
             "h": "ഹ", "ḷ": "ള", "ḻ": "ഴ", "ṟ": "റ"}
IAST_VOW = {"ai": ("ഐ", "ൈ"), "au": ("ഔ", "ൗ"), "ā": ("ആ", "ാ"), "ī": ("ഈ", "ീ"), "ū": ("ഊ", "ൂ"),
            "ṝ": ("ൠ", "ൄ"), "ṛ": ("ഋ", "ൃ"), "r̥": ("ഋ", "ൃ"), "e": ("ഏ", "േ"), "ē": ("ഏ", "േ"),
            "o": ("ഓ", "ോ"), "ō": ("ഓ", "ോ"), "a": ("അ", ""), "i": ("ഇ", "ി"), "u": ("ഉ", "ു")}
IAST_OTHER = {"ṃ": "ം", "ṁ": "ം", "ḥ": "ഃ", "'": "ഽ", "’": "ഽ"}

def iast_to_malayalam(t):
    """Sanskrit in IAST to Malayalam script (Sanskrit e and o are long), then modern spelling."""
    t = nfc(t)
    keys = sorted(list(IAST_CONS) + list(IAST_VOW) + list(IAST_OTHER), key=len, reverse=True)
    out, i, prev_cons = [], 0, False
    while i < len(t):
        for k in keys:
            if t.startswith(k, i):
                break
        else:
            k = None
        if k in IAST_CONS:
            if prev_cons: out.append(VIRAMA)
            out.append(IAST_CONS[k]); prev_cons = True
        elif k in IAST_VOW:
            out.append(IAST_VOW[k][1] if prev_cons else IAST_VOW[k][0]); prev_cons = False
        elif k in IAST_OTHER:
            if prev_cons: out.append(VIRAMA)
            out.append(IAST_OTHER[k]); prev_cons = False
        else:
            if prev_cons: out.append(VIRAMA)
            out.append(t[i]); prev_cons = False; k = t[i]
        i += len(k)
    if prev_cons: out.append(VIRAMA)
    return modern_malayalam("".join(out))

def lean_str(s): return '"' + nfc(s).replace("\\", "\\\\").replace('"', '\\"') + '"'
def lean_list(xs, indent="  "):
    return "[" + (",\n" + indent + " ").join(lean_str(x) for x in xs) + "]"

assert len(SINE_ROWS) == 24 and len(SINE_RAW) == 24
iast = [r[0] for r in SINE_ROWS]
dev = [nfc(r[1]) for r in SINE_ROWS]
mal = [modern_malayalam(to_malayalam(d)) for d in dev]

out = f"""/-!
# The verses, as text

Generated by `tools/gen_verses.py`; do not edit by hand. Every string is in Unicode NFC.
Sources are named beside each definition and in `docs/sources.md`. Romanisation and Devanagari
are copied from the sources; Malayalam is produced from the Devanagari letter by letter (the
two Unicode blocks are laid out in parallel). None of this is checked against a manuscript:
what Lean checks is what the words, as given, *say*.
-/

namespace Yukti.Verses

/-- Mādhava's sine table, 24 quarter-lines, in romanisation (ISO 15919, as printed by the
source: Wikipedia, *Madhava's sine table*, after C. K. Raju 2007). -/
def sineRowsIAST : List String :=
  {lean_list(iast)}

/-- The same 24 quarter-lines in Devanagari. -/
def sineRowsDevanagari : List String :=
  {lean_list(dev)}

/-- The same 24 quarter-lines in Malayalam script. -/
def sineRowsMalayalam : List String :=
  {lean_list(mal)}

/-- The numbers the source prints for each line, as eight digits `mmmmsstt`. -/
def sineRowsPrinted : List Nat :=
  {SINE_RAW}

/-- *vidvān tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiraḥ nirviddhāṅganarendraruṅ*: the five
numbers of Mādhava's rule for the sine, smallest first (Wikipedia, *Madhava series*;
Yuktidīpikā on Tantrasaṅgraha 2.437–2.443). -/
def sineCoeffWords : List String :=
  {lean_list(SINE_COEFF_WORDS)}

/-- The sine coefficient words in Malayalam script. -/
def sineCoeffWordsMalayalam : List String :=
  {lean_list([iast_to_malayalam(x) for x in SINE_COEFF_WORDS])}

/-- The cosine coefficient words in Malayalam script. -/
def cosineCoeffWordsMalayalam : List String :=
  {lean_list([iast_to_malayalam(x) for x in COS_COEFF_WORDS])}

/-- *stena strīpiśuna sugandhinaganud bhadrāṅgabhavyāsana mīnāṅgonarasiṃha unadhanakṛdbhureva*:
the six numbers of the rule for the cosine, smallest first. -/
def cosineCoeffWords : List String :=
  {lean_list(COS_COEFF_WORDS)}

/-- Mādhava's value of the circumference, in word-numerals (*bhūtasaṅkhyā*), as quoted in
Śaṅkara Vāriyar's *Kriyākramakarī*. -/
def madhavaPiVerse : List String :=
  {lean_list(MADHAVA_PI_VERSE)}

/-- The number-words of the first line, in order, in their stem forms (`bāhavaḥ` is the
plural of `bāhu`). Word list as in V. N. Krishnachandran, arXiv:2405.11144 (2024). -/
def madhavaPiWords : List String :=
  {lean_list(MADHAVA_PI_WORDS)}

/-- *Karaṇapaddhati*: the diameter, in kaṭapayādi. -/
def karanaDiameter : String := {lean_str(KARANA_DIAMETER)}

/-- The *Karaṇapaddhati*'s two words in Malayalam script. -/
def karanaMalayalam : List String :=
  {lean_list([iast_to_malayalam(KARANA_DIAMETER), iast_to_malayalam(KARANA_CIRCUMFERENCE)])}

/-- *Karaṇapaddhati*: the circumference for that diameter, in kaṭapayādi. -/
def karanaCircumference : String := {lean_str(KARANA_CIRCUMFERENCE)}

/-- Śaṅkaravarman, *Sadratnamālā* 4.2 (1823): the circumference of a circle of diameter
`10^17`, in kaṭapayādi, in romanisation. -/
def sadratnaIAST : String := {lean_str(SADRATNA_IAST)}

/-- The same line in Devanagari. -/
def sadratnaDevanagari : String := {lean_str(SADRATNA_DEV)}

/-- The same line in Malayalam script. -/
def sadratnaMalayalam : String := {lean_str(modern_malayalam(to_malayalam(nfc(SADRATNA_DEV))))}

/-- The last words of Mēlpattūr Nārāyaṇa Bhaṭṭatiri's *Nārāyaṇīyam*, "long life and health",
which also give the day it was finished. -/
def narayaniyamIAST : String := {lean_str(NARAYANIYAM_IAST)}

/-- The same words in Devanagari. -/
def narayaniyamDevanagari : String := {lean_str(NARAYANIYAM_DEV)}

/-- The same words in Malayalam script. -/
def narayaniyamMalayalam : String := {lean_str(modern_malayalam(to_malayalam(nfc(NARAYANIYAM_DEV))))}

/-- The *Laghuvivṛti*'s lookup table for small arcs (Śaṅkara Vāriyar, on *Tantrasaṅgraha* 2), as
quoted in V. N. Krishnachandran, arXiv:2411.08296, §6.2: six lines of kaṭapayādi. -/
def arcsinVerse : List String :=
  {lean_list(ARCSIN_VERSE)}

/-- The same verse split into its 24 numbers: for `k = 1, …, 24`, the *jyā* (`mmm ss`, arcminutes
and seconds) of the arc that exceeds its *jyā* by `k` seconds. -/
def arcsinRows : List String :=
  {lean_list(ARCSIN_ROWS)}

/-- The same 24 numbers in Malayalam script. -/
def arcsinRowsMalayalam : List String :=
  {lean_list([iast_to_malayalam(x) for x in ARCSIN_ROWS])}

/-- The values printed in Krishnachandran's Table 1, for comparison with the machine reading. -/
def arcsinPrinted : List Nat :=
  {ARCSIN_PRINTED}

end Yukti.Verses
"""
pathlib.Path("Yukti/Verses/Text.lean").write_text(out)
print("wrote Yukti/Verses/Text.lean")
