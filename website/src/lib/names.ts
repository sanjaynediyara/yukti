// Names in the script they were written in. The Kerala school wrote Sanskrit in Malayalam script
// (and the Yuktibhāṣā in Malayalam itself), so Malayalam is the first form; the romanisation follows.
export type Name = {
  ml: string;
  /** The romanisation. The field keeps its old name, `iast`, but the scheme is not plain IAST:
   * Sanskrit names, works and terms are in IAST (e, o, ṛ, ṃ), while Malayalam house, place and
   * family names use ISO 15919's ē and ō, which mark Malayalam's long e and o (IAST, made for
   * Sanskrit, does not tell long e and o from short), as in "Vaṭaśśēri Parameśvara". */
  iast: string;
  dev?: string;
  kind: "person" | "work" | "place" | "term";
  note?: string;
};

export const N: Record<string, Name> = {
  madhava: { ml: "സംഗമഗ്രാമ മാധവൻ", iast: "Saṅgamagrāma Mādhava", kind: "person", note: "c. 1340–1425; founder of the school" },
  paramesvara: { ml: "വടശ്ശേരി പരമേശ്വരൻ", iast: "Vaṭaśśēri Parameśvara", kind: "person", note: "c. 1380–1460; of Ālattiyūr on the Nila; Mādhava's student; circumradius rule; Dṛggaṇita (1431)" },
  damodara: { ml: "ദാമോദരൻ", iast: "Dāmodara", kind: "person", note: "Parameśvara's son; taught Nīlakaṇṭha" },
  nilakantha: { ml: "കേളല്ലൂർ നീലകണ്ഠ സോമയാജി", iast: "Kēḷallūr Nīlakaṇṭha Somayāji", kind: "person", note: "1444–c. 1544; Tantrasaṅgraha (1501), Āryabhaṭīyabhāṣya" },
  jyesthadeva: { ml: "ജ്യേഷ്ഠദേവൻ", iast: "Jyeṣṭhadeva", kind: "person", note: "c. 1500–1575; Yuktibhāṣā (c. 1530)" },
  sankara: { ml: "ശങ്കര വാരിയർ", iast: "Śaṅkara Vāriyar", kind: "person", note: "c. 1500–1560; Yuktidīpikā, Laghuvivṛti, Kriyākramakarī" },
  acyuta: { ml: "അച്യുത പിഷാരടി", iast: "Acyuta Piṣāraṭi", kind: "person", note: "Jyeṣṭhadeva's student" },
  melpattur: { ml: "മേല്പത്തൂർ നാരായണ ഭട്ടതിരി", iast: "Mēlpattūr Nārāyaṇa Bhaṭṭatiri", kind: "person", note: "c. 1560–1646 or 1666 (sources differ); Nārāyaṇīyam" },
  putumana: { ml: "പുതുമന സോമയാജി", iast: "Putumana Somayāji", kind: "person", note: "Karaṇapaddhati" },
  sankaravarman: { ml: "കടത്തനാട്ട് ശങ്കരവർമ്മൻ", iast: "Kaṭattanāṭṭ Śaṅkaravarman", kind: "person", note: "1774–1839; Sadratnamālā (c. 1820)" },
  ramavarma: { ml: "രാമവർമ്മ (മരു) തമ്പുരാൻ", iast: "Rāmavarma (Maru) Tampurān", kind: "person", note: "commentator; worked example of the circumference method" },
  yuktibhasa: { ml: "യുക്തിഭാഷ", iast: "Yuktibhāṣā", kind: "work", note: "Jyeṣṭhadeva, c. 1530, in Malayalam prose: the proofs" },
  tantrasangraha: { ml: "തന്ത്രസംഗ്രഹം", iast: "Tantrasaṅgraha", dev: "तन्त्रसङ्ग्रहः", kind: "work", note: "Nīlakaṇṭha, 1501, Sanskrit verse" },
  yuktidipika: { ml: "യുക്തിദീപിക", iast: "Yuktidīpikā", dev: "युक्तिदीपिका", kind: "work", note: "Śaṅkara Vāriyar's commentary on the Tantrasaṅgraha" },
  laghuvivrti: { ml: "ലഘുവിവൃതി", iast: "Laghuvivṛti", dev: "लघुविवृतिः", kind: "work", note: "Śaṅkara Vāriyar's shorter commentary on the Tantrasaṅgraha" },
  kriyakramakari: { ml: "ക്രിയാക്രമകരി", iast: "Kriyākramakarī", dev: "क्रियाक्रमकरी", kind: "work", note: "commentary on the Līlāvatī; quotes Mādhava's π" },
  karanapaddhati: { ml: "കരണപദ്ധതി", iast: "Karaṇapaddhati", dev: "करणपद्धतिः", kind: "work" },
  sadratnamala: { ml: "സദ്രത്നമാല", iast: "Sadratnamālā", dev: "सद्रत्नमाला", kind: "work" },
  aryabhatiyabhasya: { ml: "ആര്യഭടീയഭാഷ്യം", iast: "Āryabhaṭīyabhāṣya", dev: "आर्यभटीयभाष्यम्", kind: "work" },
  narayaniyam: { ml: "നാരായണീയം", iast: "Nārāyaṇīyam", dev: "नारायणीयम्", kind: "work" },
  lilavati: { ml: "ലീലാവതി", iast: "Līlāvatī", dev: "लीलावती", kind: "work", note: "Bhāskara, 1150" },
  sangamagrama: { ml: "സംഗമഗ്രാമം", iast: "Saṅgamagrāma", kind: "place", note: "usually Iriññālakkuṭa (ഇരിഞ്ഞാലക്കുട); Krishnachandran argues Kūṭallūr (കൂടല്ലൂർ)" },
  alattiyur: { ml: "ആലത്തിയൂർ", iast: "Ālattiyūr", kind: "place", note: "on the north bank of the Nila (നിള, ഭാരതപ്പുഴ)" },
  kadathanad: { ml: "കടത്തനാട്", iast: "Kaṭattanāṭ", kind: "place" },
  jya: { ml: "ജ്യാ", iast: "jyā", kind: "term", note: "R-sine, half-chord" },
  kojya: { ml: "കോടിജ്യാ", iast: "koṭijyā", kind: "term", note: "R-cosine" },
  karna: { ml: "കർണ്ണം", iast: "karṇa", kind: "term", note: "hypotenuse" },
  sankalita: { ml: "സങ്കലിതം", iast: "saṅkalita", kind: "term", note: "sum (of powers)" },
  varasankalita: { ml: "വാരസങ്കലിതം", iast: "vāra-saṅkalita", kind: "term", note: "repeated summation" },
  antyasamskara: { ml: "അന്ത്യസംസ്കാരം", iast: "antya-saṃskāra", kind: "term", note: "end correction" },
  sthaulya: { ml: "സ്ഥൗല്യം", iast: "sthaulya", kind: "term", note: "measure of inaccuracy" },
  katapayadi: { ml: "കടപയാദി", iast: "kaṭapayādi", kind: "term", note: "syllables as digits" },
  bhutasankhya: { ml: "ഭൂതസംഖ്യ", iast: "bhūtasaṅkhyā", kind: "term", note: "words as numbers" },
};
