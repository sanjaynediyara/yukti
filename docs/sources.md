# Sources

Where each verse and number in this project comes from. Lean checks what the words, as given
here, say; it does not check the words against manuscripts.

## Verse texts

| What | Used in | Taken from |
|---|---|---|
| Mādhava's sine table, 24 quarter-lines, IAST (ISO 15919) and Devanagari, and the printed values | `Yukti/Verses/Text.lean` | Wikipedia, [*Madhava's sine table*](https://en.wikipedia.org/wiki/Madhava%27s_sine_table) (revision 1381117884), which gives the verses as in C. K. Raju, *Cultural Foundations of Mathematics* (Pearson Longman, 2007). The table is preserved in Nīlakaṇṭha's *Āryabhaṭīyabhāṣya* and Śaṅkara Vāriyar's *Yuktidīpikā*. Koru's Malayalam commentary on the *Karaṇapaddhati* gives the verses slightly differently. |
| The coefficient verses *vidvāṃs …* and *stenaḥ …* | `Yukti/Verses/Text.lean` | *Yuktidīpikā* 2.437–2.438 as printed in K. V. Sarma (ed.), *Tantrasaṅgraha of Nīlakaṇṭha Somayājī with Yuktidīpikā and Laghuvivṛti of Śaṅkara* (Hoshiarpur, 1977), pp. 117–118, read from the transcription at [sankara.net](https://sankara.net/katapayadi/transcriptions/ts-1977.html) (not yet checked against the printed page by us). Wikipedia, [*Madhava series*](https://en.wikipedia.org/wiki/Madhava_series), and A. K. Bag (1976) list the same words as bare stems, with the same values. |
| Mādhava's π verse (*vibudha-netra-gaja-ahi-…*) | `Yukti/Verses/Text.lean` | Word list and values as in V. N. Krishnachandran, [*On Śankara Varman's (correct) and Mādhava's (incorrect) values for the circumferences of circles*](https://arxiv.org/abs/2405.11144), arXiv:2405.11144 (2024), who gives its source as the *Kriyākramakarī* of Śaṅkara Vāriyar. The second line (*navanikharvamite …*) is as commonly quoted. |
| *Karaṇapaddhati* π words | `Yukti/Verses/Text.lean` | Wikipedia, [*Katapayadi system*](https://en.wikipedia.org/wiki/Katapayadi_system). |
| *Sadratnamālā* 4.2 π line | `Yukti/Verses/Text.lean` | Wikipedia, *Katapayadi system*; Krishnachandran (2024). |
| *Nārāyaṇīyam*, last words | `Yukti/Verses/Text.lean` | Wikipedia, *Katapayadi system*. |
| The *Laghuvivṛti*'s arcsine table verse (*lavaṇaṃ nindyaṃ kapilā gopī …*) and the printed values compared with it; *Tantrasaṅgraha* 2.14 and 2.17 | `Yukti/Verses/Text.lean`, `Yukti/Tantrasangraha/Arcsin.lean` | V. N. Krishnachandran, [*On the computation of the arcsin function in the Kerala school*](https://arxiv.org/abs/2411.08296), arXiv:2411.08296 (2024), §§4–7 and its table. The printed values are those of K. Ramasubramanian and M. S. Sriram, *Tantrasaṅgraha of Nīlakaṇṭha Somayājī* (Hindustan Book Agency / Springer, 2011), Table 2.2, p. 94 ("as given in Laghu-vivṛti"), which the paper reproduces; we read that table from the text layer of a PDF of the book. **We have not seen any manuscript of this verse**; the division of the verse's last words into entries 23 and 24 is ours (`word_division`). |
| The kaṭapayādi rule (*nañāvacaś ca śūnyāni …*) | `Yukti/Numerals/Katapayadi.lean` | Śaṅkaravarman, *Sadratnamālā*, as quoted in Wikipedia, *Katapayadi system*. |
| Melakarta names and numbers | `Yukti/Verses/Chronograms.lean` | Standard Govindācārya numbering, as in Wikipedia, [*Melakarta*](https://en.wikipedia.org/wiki/Melakarta); spellings normalised to Sanskrit IAST here. |

## Results and history

| What | Source |
|---|---|
| Mādhava's three correction terms | Wikipedia, [*Madhava's correction term*](https://en.wikipedia.org/wiki/Madhava%27s_correction_term); the second and third appear in the *Yuktibhāṣā*, and in the commentary on the *Tantrasaṅgraha*. |
| Mādhava's circumference two units high; 40 terms with the third correction | Krishnachandran (2024), introduction and Table 3. |
| The *Yuktibhāṣā*: author, date, language, chapters, method | Wikipedia, [*Yuktibhāṣā*](https://en.wikipedia.org/wiki/Yuktibh%C4%81%E1%B9%A3%C4%81) and [*Kerala school of astronomy and mathematics*](https://en.wikipedia.org/wiki/Kerala_school_of_astronomy_and_mathematics); K. V. Sarma (tr.), K. Ramasubramanian, M. D. Srinivas, M. S. Sriram (notes), *Gaṇita-Yukti-Bhāṣā of Jyeṣṭhadeva*, 2 vols., Springer / Hindustan Book Agency, 2008. |
| Dates and lineage (Mādhava c. 1340–1425, Parameśvara, Nīlakaṇṭha 1444–1544, Jyeṣṭhadeva c. 1500–1575) | Wikipedia, [*Madhava of Sangamagrama*](https://en.wikipedia.org/wiki/Madhava_of_Sangamagrama). |
| "21 terms give 11 decimals" | Wikipedia, *Madhava of Sangamagrama* and *Yuktibhāṣā*. |
| Transmission to Europe: no manuscript evidence | Wikipedia, *Kerala school of astronomy and mathematics*, citing D. Bressoud. |
| Kali epoch JD 588465.5 | Standard; the Julian-date algorithm is E. G. Richards, *Mapping Time* (1998). |
| Śaṅkaravarman's value from the `√12` series with every fraction dropped | Krishnachandran (2024), arXiv:2405.11144, §5.1; reproduced exactly in `Yukti/PiVerses.lean`. |
| Correction terms as convergents of a continued fraction; the *sthaulya* (measure of inaccuracy); the fourth and fifth corrections; the half-*sthaulya* error bounds; the series for π derived from the corrections, with their verses (*Yuktidīpikā* on *Tantrasaṅgraha*, ch. II, vv. 287–288, 290, 292) | V. N. Krishnachandran, [*On Mādhava and his correction terms for the Mādhava-Leibniz series for π*](https://arxiv.org/abs/2405.11134), arXiv:2405.11134 (2024), §§5–8, read in full. |
| Parameśvara's rule for the circumradius of a cyclic quadrilateral | R. C. Gupta, "Parameshvara's rule for the circumradius of a cyclic quadrilateral", *Historia Mathematica* 4 (1977) 67–74; Wikipedia, [*Parameshvara Nambudiri*](https://en.wikipedia.org/wiki/Parameshvara_Nambudiri) and [*Cyclic quadrilateral*](https://en.wikipedia.org/wiki/Cyclic_quadrilateral). The rule is often credited to L'Huilier (1782). |
| Where Mādhava lived | Saṅgamagrāma is traditionally identified with Iriññālakkuṭa (Irinjalakuda). V. N. Krishnachandran, [*Saṅgamagrāma Mādhava: An Updated Biography*](https://arxiv.org/abs/2408.12096), arXiv:2408.12096 (2024), argues instead for Kūṭallūr, at the meeting of the Nila and the Kunti rivers. This project takes no side. |

## Numbers computed here, not taken from anywhere

The true values of every R-sine and coefficient, the exact defects `δ` of the corrections, and
every rounding verdict are computed and proved in Lean. The numbers in the README were first
found with Python (`mpmath`, 60 digits) and then proved.
