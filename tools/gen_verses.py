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

# The coefficient verses: Yuktidipika 2.437-2.438, as printed in K. V. Sarma's edition of the
# Tantrasangraha (1977), pp. 117-118 (read from the transcription at
# https://sankara.net/katapayadi/transcriptions/ts-1977.html). Wikipedia ("Madhava series") and
# Bag (1976) list the same words as bare stems, without case endings; the values agree.
SINE_COEFF_WORDS = ["vidvāṃs", "tunnabalaḥ", "kavīśanicayaḥ", "sarvārthaśīlasthiro", "nirviddhāṅganarendraruṅ"]
COS_COEFF_WORDS = ["stenaḥ", "strīpiśunaḥ", "sugandhinaganud", "bhadrāṅgabhavyāsano", "mīnāṅgo narasiṃha", "ūnadhanakṛdbhūreva"]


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
IAST_VOW = {"ai": ("ഐ", "ൈ"), "au": ("ഔ", "\u0d4c"), "ā": ("ആ", "ാ"), "ī": ("ഈ", "ീ"), "ū": ("ഊ", "ൂ"),
            "ṝ": ("ൠ", "ൄ"), "ṛ": ("ഋ", "ൃ"), "r̥": ("ഋ", "ൃ"), "e": ("ഏ", "േ"), "ē": ("ഏ", "േ"),
            "o": ("ഓ", "ോ"), "ō": ("ഓ", "ോ"), "a": ("അ", ""), "i": ("ഇ", "ി"), "u": ("ഉ", "ു")}
IAST_OTHER = {"ṃ": "ം", "ṁ": "ം", "ḥ": "ഃ", "'": "ഽ", "’": "ഽ"}

def iast_to_malayalam(t):
    """Sanskrit in IAST to Malayalam script (Sanskrit e and o are long), in modern spelling."""
    return modern_malayalam(iast_to_malayalam_raw(t)).replace("||", "॥").replace("|", "।")

def iast_to_devanagari(t):
    """Sanskrit in IAST to Devanagari, through the parallel Unicode layout."""
    out = []
    for ch in iast_to_malayalam_raw(t):
        u = ord(ch)
        out.append(chr(u - 0x400) if 0x0D00 <= u <= 0x0D7F else ch)
    return "".join(out).replace("||", "॥").replace("|", "।")

def iast_to_malayalam_raw(t):
    """Sanskrit in IAST to Malayalam script, letter for letter, before modern spelling."""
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
    return "".join(out)

# The seventh verse of the sine table (no numbers): what the table is. Wikipedia, as for the table.
SINE_VERSE7_DEV = "तत्परादिकलान्तास्तु महाज्या माधवोदिताः । स्वस्वपूर्वविशुद्धे तु शिष्टास्तत्खण्डमौर्विकाः ॥"
SINE_VERSE7_IAST = "tatparādikalāntāstu mahājyā mādhavoditāḥ | svasvapūrvaviśuddhe tu śiṣṭāstatkhaṇḍamaurvikāḥ ||"
# Tantrasangraha 2.14 and 2.17, as quoted in IAST by Krishnachandran, arXiv:2411.08296, sections 7.1 and 4.1.
TS_2_14 = "jyayorāsannayorbhedabhaktastatkoṭiyogataḥ | chedastena hṛtādvighnā trijyā taddhanurantaram ||"
TS_2_17 = "śiṣṭacāpaghanaṣaṣṭhabhāgato vistarārdhakṛtibhaktavarjitam | śiṣṭacāpamiha śiñjinī bhavet spaṣṭatā bhavati cālpatāvaśāt ||"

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

/-- The seventh verse of the sine table, in its four quarter-lines (no numbers). -/
def sineVerse7Padas : List String :=
  {lean_list(["tatparādikalāntāstu", "mahājyā mādhavoditāḥ", "svasvapūrvaviśuddhe tu", "śiṣṭāstatkhaṇḍamaurvikāḥ"])}

/-- *Tantrasaṅgraha* 2.14 (Nīlakaṇṭha's rule for large sines), four quarter-lines, as quoted by
Krishnachandran, arXiv:2411.08296, §7.1. -/
def ts214Padas : List String :=
  {lean_list(["jyayorāsannayorbheda", "bhaktastatkoṭiyogataḥ", "chedastena hṛtādvighnā", "trijyā taddhanurantaram"])}

/-- *Tantrasaṅgraha* 2.17 (Somayājī's small-arc rule), four quarter-lines, as quoted by
Krishnachandran, arXiv:2411.08296, §4.1. -/
def ts217Padas : List String :=
  {lean_list(["śiṣṭacāpaghanaṣaṣṭhabhāgato", "vistarārdhakṛtibhaktavarjitam", "śiṣṭacāpamiha śiñjinī bhavet", "spaṣṭatā bhavati cālpatāvaśāt"])}

/-- The first quarter-line of the sine-coefficient verse (*Yuktidīpikā* 2.437), as printed in
K. V. Sarma's 1977 edition, p. 117. -/
def vidvanPada : String := "vidvāṃs tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiro"

/-- The first quarter-line of the cosine-coefficient verse (*Yuktidīpikā* 2.438), as printed in
K. V. Sarma's 1977 edition, p. 118. -/
def stenaPada : String := "stenaḥ strīpiśunaḥ sugandhinaganud bhadrāṅgabhavyāsano"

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

/-- The values printed in K. Ramasubramanian and M. S. Sriram, *Tantrasaṅgraha of Nīlakaṇṭha
Somayājī* (2011), Table 2.2, p. 94 ("as given in Laghu-vivṛti"), and reproduced as Table 1 of
Krishnachandran, arXiv:2411.08296: for comparison with the machine reading of the verse. -/
def arcsinPrinted : List Nat :=
  {ARCSIN_PRINTED}

end Yukti.Verses
"""
pathlib.Path("Yukti/Verses/Text.lean").write_text(out)
print("wrote Yukti/Verses/Text.lean")


# ---- one theorem per line, and the display data for the website ----------------------------
import json as _json
def sexa(n): return f"{n // 10000}′ {n // 100 % 100:02d}″ {n % 100:02d}‴"
units = []   # (theorem name, malayalam, iast, value, docstring)
for k, (ml, ia, v) in enumerate(zip(mal, iast, SINE_RAW), 1):
    deg = f"{k * 3.75:.2f}".rstrip("0").rstrip(".")
    units.append((f"sine_line_{k:02d}", ml, ia, v, f"Line {k} of Mādhava's sine table, *{ia}*, reads `{v}`: {sexa(v)}, the R-sine of {deg}°."))
arc_vals = [10543, 13311, 15226, 16746, 18043, 19202, 20209, 21120, 21947, 22738, 23458, 24152,
            24824, 25436, 26031, 26610, 27136, 27649, 28150, 28640, 29122, 29555, 30019, 30436]
for k, (row, v) in enumerate(zip(ARCSIN_ROWS, arc_vals), 1):
    units.append((f"arcsin_line_{k:02d}", iast_to_malayalam(row), row, v, f"Entry {k} of the *Laghuvivṛti*'s arcsine table, *{row}*, reads `{v}`: {v // 100}′ {v % 100:02d}″, the sine of the arc that exceeds it by {k}″."))
sine_c = [44, 3306, 160541, 2735747, 22203940]; cos_c = [6, 512, 30937, 714324, 8720305, 42410900]
for j, (w, v) in enumerate(zip(SINE_COEFF_WORDS, sine_c)):
    units.append((f"vidvan_word_{j + 1}", iast_to_malayalam(w), w, v, f"Word {j + 1} of the sine-coefficient verse, *{w}*, reads `{v}`."))
for j, (w, v) in enumerate(zip(COS_COEFF_WORDS, cos_c)):
    units.append((f"stena_word_{j + 1}", iast_to_malayalam(w), w, v, f"Word {j + 1} of the cosine-coefficient verse, *{w}*, reads `{v}`."))
units.append(("sadratna_line", modern_malayalam(to_malayalam(nfc(SADRATNA_DEV))), SADRATNA_IAST, 314159265358979324, "Śaṅkaravarman's line, *" + SADRATNA_IAST + "*, reads `314159265358979324`."))
units.append(("narayaniyam_line", modern_malayalam(to_malayalam(nfc(NARAYANIYAM_DEV))), NARAYANIYAM_IAST, 1712210, "The *Nārāyaṇīyam*'s last words, *" + NARAYANIYAM_IAST + "*, read `1712210`."))
units.append(("karana_diameter_line", iast_to_malayalam(KARANA_DIAMETER), KARANA_DIAMETER, 10**10, "The *Karaṇapaddhati*'s diameter word reads `10000000000`."))
units.append(("karana_circumference_line", iast_to_malayalam(KARANA_CIRCUMFERENCE), KARANA_CIRCUMFERENCE, 31415926536, "The *Karaṇapaddhati*'s circumference word reads `31415926536`."))

lines = ["import Yukti.Numerals.Katapayadi", "", "/-!", "# One theorem per line", "",
         "Generated by `tools/gen_verses.py`; do not edit by hand. Each theorem is one line or word of a",
         "verse, written in Malayalam script, read by machine: the kernel itself checks the number. The",
         "website links every line to its theorem here.", "-/", "", "namespace Yukti.Verses.Lines", "",
         "open Yukti.Katapayadi", ""]
for name, ml, ia, v, doc in units:
    lines += [f"/-- {doc} -/", f"theorem {name} : ofMalayalam {lean_str(ml)} = some {v} := by", "  decide +kernel", ""]
lines += ["end Yukti.Verses.Lines", ""]
pathlib.Path("Yukti/Verses/Lines.lean").write_text("\n".join(lines))

disp = {
  "units": {name: {"ml": ml, "dev": iast_to_devanagari(ia), "iast": nfc(ia), "value": str(v), "theorem": "Yukti.Verses.Lines." + name} for name, ml, ia, v, doc in units},
  "sineVerse7": {"ml": modern_malayalam(to_malayalam(nfc(SINE_VERSE7_DEV))), "dev": nfc(SINE_VERSE7_DEV), "iast": nfc(SINE_VERSE7_IAST)},
  "ts214": {"ml": iast_to_malayalam(TS_2_14), "dev": iast_to_devanagari(TS_2_14), "iast": nfc(TS_2_14)},
  "ts217": {"ml": iast_to_malayalam(TS_2_17), "dev": iast_to_devanagari(TS_2_17), "iast": nfc(TS_2_17)},
  "arcsinVerse": {"iast": [nfc(x) for x in ARCSIN_VERSE], "ml": [iast_to_malayalam(x) for x in ARCSIN_VERSE], "dev": [iast_to_devanagari(x) for x in ARCSIN_VERSE]},
}
# Devanagari for the sine rows comes from the source, not from transliteration
for k, d in enumerate(dev, 1):
    disp["units"][f"sine_line_{k:02d}"]["dev"] = d
pathlib.Path("website/src/data/verse-display.json").write_text(_json.dumps(disp, ensure_ascii=False, indent=1))
print("wrote Yukti/Verses/Lines.lean (", len(units), "theorems ) and website/src/data/verse-display.json")


# ---- witnesses: independent copies of the verses (docs/witnesses.json) -----------------------
W = _json.loads(pathlib.Path("docs/witnesses.json").read_text())
wl = ["import Yukti.Verses.Text", "import Yukti.Numerals.Katapayadi", "", "/-!", "# Witnesses",
      "", "Generated by `tools/gen_verses.py` from `docs/witnesses.json`; do not edit by hand.", "",
      "A *witness* is an independent copy of a verse: a palm-leaf manuscript, an edition, a book that",
      "prints the verse's values. Each reading is recorded as its reader transcribed it, in the",
      "spelling of the witness. Lean reads the number in the witness's own words and compares it",
      "with our text. A reading marked *draft* has not yet been checked against the image by a",
      "second person: the theorem then proves what the transcription says, not what the leaf says.",
      "-/", "", "namespace Yukti.Verses.Witnesses", "", "open Yukti.Katapayadi Yukti.Verses", ""]
wjson = []
for w in W["witnesses"]:
    v = W["verses"][w["verse"]]; ident = w["id"] + "_" + w["verse"]
    status = f"read by {w['read_by']}; " + (f"checked by {w['checked_by']}" if w.get("checked_by") else "not yet checked by a second reader")
    thm = None
    if "numeric" in w:
        wl += [f"/-- {w['label']}, {w['where']}: the number words as written ({status}). -/",
               f"def {ident} : String := {lean_str(w['numeric'])}", "",
               f"/-- The {v['title']} in {w['label']} reads `{v['value']}`, the same number as our text. -/",
               f"theorem {ident}_agrees : ofMalayalam {ident} = some {v['value']} ∧",
               f"    ofMalayalam {ident} = ofMalayalam {v['ours']} := by", "  decide +kernel", ""]
        thm = f"{ident}_agrees"
    elif "values" in w:
        wl += [f"/-- {w['label']}, {w['where']}, prints the values {w['values_shown']} ({status}). -/",
               f"def {ident} : List Nat := {w['values']}", "",
               f"/-- The values printed in {w['label']} are the values our reading of the words gives. -/",
               f"theorem {ident}_agrees : {v['ours']}.mapM ofIAST = some {ident} := by", "  decide +kernel", ""]
        thm = f"{ident}_agrees"
    wjson.append({**w, "verse_title": v["title"], "theorem": thm})
wl += ["end Yukti.Verses.Witnesses", ""]
pathlib.Path("Yukti/Verses/Witnesses.lean").write_text("\n".join(wl))
pathlib.Path("website/src/data/witnesses.json").write_text(_json.dumps(wjson, ensure_ascii=False, indent=1))
print("wrote Yukti/Verses/Witnesses.lean (", sum(1 for w in wjson if w["theorem"]), "theorems ) and website/src/data/witnesses.json")
