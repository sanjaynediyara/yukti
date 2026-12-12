# Yukti <sub>(യുക്തി)</sub>

**The Kerala school of mathematics, as proofs a computer can check.**

**Website: [yukti.sanjaynediyara.workers.dev](https://yukti.sanjaynediyara.workers.dev)**

Between about 1350 and 1600, a line of teachers and students in central Kerala found the
infinite series for π, the sine and the arctangent, two centuries before Europe; worked out how
to correct a series cut short; and wrote the reasons down, in Malayalam, in Jyeṣṭhadeva's
*Yuktibhāṣā* (c. 1530). Their numbers were written as verse, in two codes: kaṭapayādi, where
each syllable is a digit, and *bhūtasaṅkhyā*, where each word names a number (*netra*, "eye",
is 2; *vibudha*, "god", is 33, for the thirty-three gods).

*Yukti* is Malayalam and Sanskrit for "reasoning", and *Yuktibhāṣā* means "the language of
reasoning". This project puts that reasoning, and those verses, in Lean 4: it reads the verses
by machine in romanisation, Devanagari and Malayalam script, checks every number they encode
against the true value, and proves Mādhava's series for π/4 and for the sine by following
Jyeṣṭhadeva's argument.

| | |
|---|---|
| Lean | <!--n:lines-->7,818<!--/n--> lines in <!--n:files-->26<!--/n--> files; <!--n:theorems-->484<!--/n--> theorems and lemmas (including the restatements in `Findings.lean` and one theorem per verse line); 0 `sorry`; standard axioms only (<!--n:audited-->739<!--/n--> checked) |
| Verses read by machine | Mādhava's sine table (24 lines × 3 scripts), 11 coefficient words, the *Laghuvivṛti*'s arcsine table (24 entries), 3 values of π, 1 chronogram, 21 rāga names |
| Second engine | the website's JavaScript decoder, written from Lean's to the same rules, agrees with Lean on <!--n:readings-->13,960<!--/n--> readings: <!--n:numbers-->2,706<!--/n--> that give a number and <!--n:refused-->11,254<!--/n--> that both refuse (wrong script, or deliberately spoiled text); and on <!--n:pastes-->2,330<!--/n--> pastes with verse punctuation where the script has to be detected |

The mathematical findings below are restated and proved in [`Yukti/Findings.lean`](Yukti/Findings.lean);
supporting details are proved in the modules linked from each section. Decimals quoted for
comparison, such as a true value of `44.54‴`, were computed; Lean proves what the comparison
rests on (here, that the true value lies between `44.5‴` and `45‴`), and the few other numbers
that are only computed say so. The verse texts, dates and attributions are not theorems: they
rest on the sources in [`docs/sources.md`](docs/sources.md).

Yukti is inspired by, and modelled on, [Leanvidhan](https://github.com/Kuberwastaken/leanvidhan)
by Kuber Mehta, which does the same for India's Constitution. See [Credits](#credits).

## Results

Some of these are new; several are other scholars' findings, proved here, and are credited where
they appear.

### Jyeṣṭhadeva's proof holds, with one gap filled

The *Yuktibhāṣā* proves `π/4 = 1 − 1/3 + 1/5 − ⋯` by dividing the side of a square into `n`
parts, joining each mark to the centre, estimating each small arc by similar triangles,
expanding `1/(1+x²)`, and summing powers (*saṅkalita*). Lean follows its outline step by step
([`Circle.lean`](Yukti/Yuktibhasa/Circle.lean), [`Sankalita.lean`](Yukti/Yuktibhasa/Sankalita.lean)),
proving each step rigorously. Two steps go by modern routes rather than the text's: each small
arc via the sine subtraction formula (the text uses similar triangles), and the sums of powers by
a telescoping bound (the text builds each sum from the one below). The proof does not use
Mathlib's own proof of the series: [`tools/Depends.lean`](tools/Depends.lean),
run by the audit, walks all <!--n:deps_pi-->28,552<!--/n--> declarations the proof depends on and fails
if `Real.tendsto_sum_pi_div_four`, `Real.hasSum_arctan` or any integral is among them. What it
does take from Mathlib: the arc is Mathlib's `arctan`, with three inequalities, `sin x ≤ x`,
`x − sin x ≤ x³/6` and `arctan x ≤ x`, which Mathlib proves by modern analysis (the first from a
Taylor bound, the other two with derivatives). The *Yuktibhāṣā* states no
inequality here: it treats each very small arc as equal to its half-chord (*jyā*).

Where the text simplifies, Lean measures the simplification. In §6.3.2 Jyeṣṭhadeva replaces the
product of two neighbouring hypotenuses by half the sum of their squares, and division by that
half-sum by division by each square separately, adding the results and halving. Lean shows that
the true sum of the Rsines lies between these two versions, that they differ by at most `1/n²`,
and that the second is exactly the average of the two endpoint sums: the trapezoid rule
(`yb632_bracket`, `yb632_close`, `avgQuotSum_eq`).

Where the 1530 text treats the difference as negligible once `n` is very large, Lean bounds it
explicitly, for every `n` (`π/4` lies between `L n` and `U n + 1/(6n²)`; comparing each arc with
its tangent rather than its half-chord removes the `1/(6n²)`: `quarter_le_upperSum`). The one
real gap: the text expands `1/(1+x²)` as `1 − x² + x⁴ − ⋯` by repeatedly correcting an
approximation. After any `m` corrections that is exact, with a remainder still divided by
`1 + x²`, and the text then drops what is left as small. At the corner of the square, `x = 1`,
it is not small for any `m` and the expansion does not converge, so Lean keeps the remainder and
bounds its sum. Doing so gives more than the series: after `m` terms the error has the sign of
the next term and is no larger than it (`madhava_remainder`).

### The sine series, by the *Yuktibhāṣā*'s route

Chapter 7 of the *Yuktibhāṣā* gets `sin s = s − s³/3! + s⁵/5! − ⋯` without any calculus as we
know it: cut the arc into `n` equal pieces; the second differences of the sines are proportional
to the sines themselves; summing twice expresses each sine through the smaller ones; and feeding
"the sine is about the arc" back in, again and again, produces `s³/3!`, `s⁵/5!`, …. The text
evaluates the sums this gives as repeated sums of `1, 2, …, n` (*vāra-saṅkalita*) and works out
the versine (*śara*) alongside; Lean works with the sine alone and uses sums of powers, which
give the same terms. Lean proves each step ([`Sine.lean`](Yukti/Yuktibhasa/Sine.lean)): the
second-difference law (from the addition formula; the text gets it from similar triangles) and
the repeated-summation identity exactly, for every `n`; then the limit, with explicit bounds at
every stage, so that, for `s ≥ 0`, partial sums with an even number of terms lie below `sin s`
and those with an odd number above.
The proof does not use Mathlib's sine series or its Taylor bounds (the same check walks its
<!--n:deps_sine-->28,325<!--/n--> dependencies). It is not free of calculus, though: two helper facts,
`sin x ≤ x` and `n·sin(s/n) → s`, are proved from the derivative of the sine, and the
bookkeeping that carries inequalities through the limit is modern. Both are marked in the source.
Mathlib defines the sine itself through the exponential series; the check ensures only that no
theorem expanding the sine as a series, or bounding it by its Taylor polynomials, is used.

### Mādhava's three corrections have explicit error bounds

A series cut after `n` terms can be corrected by guessing the rest. Three guesses are credited
to Mādhava, `1/(4n)`, `n/(4n²+1)` and `(n²+1)/(4n³+5n)`. The Kerala texts state the second and
third as rules; the first is not stated as one, but is the step the *Yuktibhāṣā* takes on the way
to the second (Krishnachandran, arXiv:2405.11134, §§4.1, 6.1). The *Yuktibhāṣā*'s test for a
good guess is that two consecutive guesses should add up to the term between them. Lean proves
the bound that follows from it ([`Correction.lean`](Yukti/Madhava/Correction.lean)), which is
already in the literature (Sarma et al. 2008, vol. I, pp. 201–207): if a correction tends to
zero, misses this by `δ(n)`, and `δ` shrinks steadily, the true error lies between `δ(n) − δ(n+1)` and
`δ(n)`. For the three corrections `δ` is exactly

| correction | `δ(n)` | error shrinks like |
|---|---|---|
| `1/(4n)` | `−1 / (4n(n+1)(2n+1))` | `1/n³` |
| `n/(4n²+1)` | `4 / ((2n+1)(4n²+1)(4n²+8n+5))` | `1/n⁵` |
| `(n²+1)/(4n³+5n)` | `−9 / (n(n+1)(2n+1)(4n²+5)(4n²+8n+9))` | `1/n⁷` |

So fifty terms and the third correction pin π to within `1.35 × 10⁻¹²` (`fifty_terms`).

The Kerala texts call this quantity the *sthaulya*, the "grossness" of a correction, and work it
out exactly for the first two corrections (the terms of the fast series below). Three results
from V. N. Krishnachandran's paper (arXiv:2405.11134) are proved in
[`Sthaulya.lean`](Yukti/Madhava/Sthaulya.lean). First, a second two-sided bound, from his §7.1
(where he cites P. Calabrese, 1962): the error is more than half the defect and, a step later,
less than half of it. Computed exactly, this is tighter than the first bound only from 5, 8 and
11 terms on for the three corrections. Second, that Mādhava's three corrections are the first
three convergents of the continued fraction `1/(4n + 2²/(4n + 4²/(4n + ⋯)))` for the rest of the
series, an expansion he cites from C. T. Rajagopal and M. S. Rangachari (1978) and J. Dutka
(1982); Lean proves the three identities, not the infinite expansion. Third, his own fourth and
fifth corrections, the next convergents, with which twenty terms pin π to within
`1.02 × 10⁻¹³` (`twenty_terms_F5`). The corrections also turn the slow series into fast ones, as
the Kerala texts did: the *Yuktidīpikā*'s fifth-power series
`π/4 = 4/(1⁵+4·1) − 4/(3⁵+4·3) + 4/(5⁵+4·5) − ⋯` (ch. II, vv. 287–288) and verse 292's
`π/4 = 1/2 + 1/(2²−1) − 1/(4²−1) + ⋯` are proved, and so are the two series for `π/8` the
*Yuktibhāṣā* quotes, though those two are not faster: their partial sums are half those of
`1 − 1/3 + 1/5 − ⋯`, taken in pairs (`S_pairs`, `S_pairs'`). Forty terms with the third
correction and the final fraction dropped give the circumference in Mādhava's verse,
`2 827 433 388 233` for a diameter of `9 × 10¹¹` (`forty_terms_floor`). That is not an
explanation of his number: as terms are added the value passes through `…233` on its way down,
at 38 to 46 terms depending on how fractions are handled, and Krishnachandran, in whose Table 3
these values appear (arXiv:2405.11144), concludes that the series does not account for it.

### Three values of π: one off by two, one exact to eighteen digits

| source | code | diameter | circumference | verdict |
|---|---|---|---|---|
| Mādhava (in the *Kriyākramakarī*) | bhūtasaṅkhyā | 9 × 10¹¹ | 2 827 433 388 233 | ratio right to 11 places; circumference 2.1–2.2 units high |
| *Karaṇapaddhati* | kaṭapayādi | 10¹⁰ | 31 415 926 536 | nearest whole number |
| Śaṅkaravarman, *Sadratnamālā* (c. 1820) | kaṭapayādi | 10¹⁷ | 314 159 265 358 979 324 | nearest whole number |

Mādhava's verse is split by hand into its eleven number-words, given as stems as in
Krishnachandran's paper (arXiv:2405.11144): *vibudha* 33, *netra* 2, *gaja* 8, *ahi* 8,
*hutāśana* 3, *tri* 3, *guṇa* 3, *veda* 4, *bha* 27, *vāraṇa* 8, *bāhu* 2, read leftward. Read by
machine, they give a ratio that is π to eleven places, but the circumference is not the nearest
whole number: the true one is between `…230.8` and `…230.9` ([`PiVerses.lean`](Yukti/PiVerses.lean)).
Krishnachandran pointed this out in 2024; here it is proved, together with Śaṅkaravarman's value,
which is right to the unit.

Krishnachandran also showed how Śaṅkaravarman could have got it: Mādhava's `√12` series for a
diameter of `10¹⁷`, with "the fractional parts in the results of every operation" ignored, gives
exactly `314 159 265 358 979 324`. Lean redoes the computation in whole numbers: the 17 added
terms sum to `354 623 317 218 212 158`, the 16 subtracted to `40 464 051 859 232 834`, every
later term is zero (`sankaraTerm_eq_zero`), and the difference is the *Sadratnamālā*'s number
(`sadratna_by_truncation`).

### Mādhava's sine table: 23 of 24 values exact to the nearest third, proved

That the table is correctly rounded except at 15° is already known (the Wikipedia article the
verses are taken from notes it); what is added is a proof of all 24 comparisons.

The six verses *śreṣṭhaṃ nāma variṣṭhānāṃ …* give R·sin at every 3¾°, to thirds of arc
(1/216 000 of a degree). Mādhava's own work containing them has not been found: they are known
from later works, Nīlakaṇṭha's *Āryabhaṭīyabhāṣya* and Śaṅkara Vāriyar's *Laghuvivṛti*, and a
seventh verse calls the values *mahājyā mādhavoditāḥ*, "the great sines stated by Mādhava".
Read by machine in all three scripts, the six verses give the table
(`sine_verse_gives_table`; for Devanagari and Malayalam, `sine_rows_devanagari`,
`sine_rows_malayalam` and `sine_rows_are_table`), and 23 of the 24 values are the true value
rounded to the nearest third. The margins are fine: at 37½° the true value is 0.492 of a third
from the entry (computed; Lean proves it is under a half). The exception is R sin 15°, printed
`889′45″15‴`; the true value is `889′45″15.61‴`, so `16‴` is nearest
([`SineTable.lean`](Yukti/Madhava/SineTable.lean)).

### The sine table confirms ḷa = 9

Two lines of the table contain `ḷa` (ള). The rule numbers the letters from `ya` onward, and in
the Malayalam order of the alphabet `ḷa` comes after `ha`, which makes it 9. Lean checks this
against the table: of the ten digits `ḷa` could stand for, only 9 makes both lines give the
numbers the source prints (`lla_is_nine`), and at those two places the printed numbers are the
true sines to the nearest third (`sine_rows_are_table`, `sineTable_nearest`). (This project's
decoder first had it as 3, a variant of `la`; the table refused.)

### Two coefficients below their nearest value, one of them only just

Mādhava's rules for the sine and the versine (*śara*, `R − R cos`) of any arc use eleven
numbers, given in two verses, *vidvāṃs tunnabalaḥ …* and *stenaḥ strīpiśunaḥ …*. They too
are known only from later works: our text is the *Yuktidīpikā*'s (vv. 2.437–2.438), as
transcribed from K. V. Sarma's 1977 edition (pp. 117–118) at sankara.net and not yet checked
against the printed page; a heading there calls them *mādhavoditāni*, "stated by Mādhava".
Against the exact radius `10800/π`, nine are the nearest third and two are below it: `44‴` for a
true `44.54‴`, and `872′3″5‴` for `872′3″5.514‴`. The second is a near-tie, only `0.014‴` past
the rounding point: computed from the verse's own previous coefficient, `4241′9″0‴`, by the
rule's step (multiply by `(π/2)²/12`), `…5‴` is the nearest third (`c4_from_verse_c2`). With
the verse's numbers the sine rule gives Mādhava's radius `3437′44″48‴` at 90° (A. K. Bag noted
this, *Indian Journal of History of Science* 11, 1976, p. 56), and so does the versine rule, so
the cosine there, the radius minus the versine, is `0`; with the nearest thirds each misses by one
([`Coefficients.lean`](Yukti/Madhava/Coefficients.lean)). Whether `44` was chosen for that is a
reading, not a result: it is also what one gets by folding the series' neglected tail into the
last coefficient (`43.84‴`, `tail_folded`), and both true values sit close to a rounding point.
The sine rule is within three thirds of the true sine across the whole quadrant
(`sineRule_accurate`). That is a proved bound, not a sharp one: computed numerically, the error
never exceeds about `0.37‴`, reached at 90°.

### The metre checks the transcription; corrections are proposed, never applied

Sanskrit verse has strict patterns of heavy and light syllables, so a miscopied syllable often
breaks the metre. Lean scans the verses it reads ([`Prosody.lean`](Yukti/Script/Prosody.lean),
[`Chandas.lean`](Yukti/Chandas.lean)): all 24 quarter-lines of Mādhava's sine table are
*anuṣṭubh* (21 regular, two *ma-vipulā* and one *ra-vipulā*, each with its word break where the
variant needs it), as are the table's seventh verse and *Tantrasaṅgraha* 2.14; his π verse is
*drutavilambita*, *Tantrasaṅgraha* 2.17 is *rathoddhatā*, and the first quarter of each
coefficient verse, as transcribed from Sarma's edition, is *śārdūlavikrīḍita* (our text has only
those quarters in full). (A bare list of their code words, as Wikipedia gives it, does not scan:
the case endings matter.) The short number phrases (the *Karaṇapaddhati*'s and *Sadratnamālā*'s
values of π, the *Nārāyaṇīyam*'s date) are not scanned.
The metre flags one place to check in our source: the last half-line of the arcsine verse has
31 morae where *gīti* needs 30.

We never change a verse. For several of the values that are off, Lean lists every change of one
syllable (for Mādhava's π verse, of one word) that would fix it
([`Emend.lean`](Yukti/Verses/Emend.lean)), shown beside the text as a proposal. Sometimes that
narrows down where a discrepancy could have come from: no single word of Mādhava's π verse can be
swapped for another word-numeral in our dictionary (17 values; none means 31) to give the nearest
circumference, so a one-word copying slip does not explain it; and the only one-digit "fix" for
R sin 15° changes the first syllable of *madhyamaṁ* to one whose consonant, alone or last in a
conjunct, is *c*, *t* or *ṣ* (*cadhyamaṁ*, *tadhyamaṁ*, …), which gives no word we know of.
Neither shows what Mādhava himself computed: copying can go wrong in other ways. And sometimes
the "fix" is wrong: the coefficient 44‴ would be "corrected" to 45‴ by one syllable, but that
would break Mādhava's sine rule at 90°.

### Twenty-one terms is not quite eleven decimals

It is often said that Mādhava's `√12` series, `π = √12 (1 − 1/(3·3) + 1/(5·3²) − ⋯)`, gives
eleven decimals in 21 terms. The 21-term sum is `5.8`–`5.9 × 10⁻¹²` above π, just over half a
unit in the eleventh place, so it rounds to `3.14159265360`; 22 terms round to π's
`3.14159265359` ([`Series.lean`](Yukti/Madhava/Series.lean)). Truncated rather than rounded, 21
terms give `3.14159265359`, which is presumably where the claim comes from.

### Arcsine in the *Tantrasaṅgraha*: the verse and the printed table differ

V. N. Krishnachandran (arXiv:2411.08296) collects four ways the Kerala school computed the arc
from its sine. Lean checks them ([`Arcsin.lean`](Yukti/Tantrasangraha/Arcsin.lean)):

- **The lookup table** of Śaṅkara Vāriyar's *Laghuvivṛti* (ലഘുവിവൃതി): 24 sines, in kaṭapayādi
  verse, of the arcs that exceed their sine by 1, 2, …, 24 seconds. Read by machine from
  Krishnachandran's romanisation of the verse (his §6.2), its own words encode values one second
  higher than the printed table at three entries (7, 18, 23). The printed table is Ramasubramanian
  and Sriram's (*Tantrasaṅgraha*, 2011, Table 2.2, "as given in Laghu-vivṛti"), reproduced in
  Krishnachandran's paper. The three words are exactly those that begin with *dh*, which is 9 and
  gives the units of the seconds; the printed values have 8 there, though inside
  *savadhūṭīndro* (k = 9) and *mamāśādhātrī* (k = 22) they agree with 9 (`dh_positions`). The
  OCR text of the 1958 Trivandrum edition of the *Laghuvivṛti* also has *dh* in all three words
  (we have not checked its page images). We have not seen a manuscript, nor compared the verse as
  Ramasubramanian and Sriram print it, so we cannot say whether the lower values go back further
  than 2011. At entries 7 and 18 the verse's value is the correctly rounded one. At
  entry 7 that is nearly a tie (the exact value is about 202′08.52″, just past the midpoint;
  `entry7_tie`), so there the reading rests on the letter. At entry 23 the verse (300′19″) is
  closer than the printed 300′18″, but the nearest second is 300′20″. One editorial choice is
  ours: we divide the end of the verse as *dhūpo'gnīnāmbu* | *tilavanagaḥ*, where the paper
  prints *dhūpo'gnīnā* | *mbutilavanagaḥ*; only the first division decodes to values of the right
  size, and Lean proves that. For 21 of the 24 entries the verse gives the exact value to the
  nearest second. The cube-root rule offered as the table's rationale gives the *arc* to within
  3″ at `k = 24` (`cubic_is_arc`); read as giving the sine, it is over 20″ off there
  (`cubic_rule_off`). (Stated for the exact arc; Lean proves it exists and is unique,
  `exists_arc`.)
- **Śaṅkara Vāriyar's iteration** reproduces both of Krishnachandran's worked examples to the
  third, and its first eight coefficients, stable from the seventh iterate on, are the
  ternary-tree numbers 1, 1, 3, 12, 55, 273, 1428, 7752 (OEIS A001764), with Krishnachandran's
  closed form `(2/√(3t)) sin(⅓ arcsin(3√(3t) x/2))` a root of `s = x + t s³`.
- **Nīlakaṇṭha's rule for large sines** is exactly `2r tan(Δθ/2)`, off by `4″49‴` (between 289
  and 289½ thirds) for a 225′ step; on Krishnachandran's worked example (§7.4, the arc whose sine
  is 3000′, from Mādhava's table) it gives an arc whose sine is within one third of 3000′; the
  arc itself is between one and two thirds above the true arc (`large_arc_example_arc`).
- **Nīlakaṇṭha's small-arc rules**: `|R sin(s/R) − (s − s³/6R²)| ≤ s⁵/120R⁴` for `s ≥ 0`
  (*Tantrasaṅgraha* 2.17), and, run backwards, `|arcsin x − (x + x³/6)| ≤ x⁵/9` for
  `0 ≤ x ≤ ½` (*Tantrasaṅgraha* 2.37 as Śaṅkara Vāriyar explains it; the first step of his
  iteration).

### Parameśvara's radius, 350 years before L'Huilier

Vaṭaśśēri Parameśvaran (വടശ്ശേരി പരമേശ്വരൻ) of Ālattiyūr (ആലത്തിയൂർ) on the Nila, Mādhava's student, gave the radius of the circle
through a quadrilateral from its four sides alone:

`R = ¼ √( (ab+cd)(ac+bd)(ad+bc) / ((s−a)(s−b)(s−c)(s−d)) )`, `s` the half-perimeter.

Europe credits it to L'Huilier (1782); R. C. Gupta (1977) showed Parameśvara had it in the 1400s.
Lean proves it for any four points on a circle taken in order
([`Paramesvara.lean`](Yukti/Paramesvara.lean)), with sides as distances and area by the shoelace
formula, together with the classical results it is traditionally derived from, proved alongside
it from the same sine identities (only Brahmagupta's formula is a step in the Lean proof):
Ptolemy's theorem (`pq = ac + bd`; Mathlib already has it, in its own geometric form, and it is
proved again here in the same setting as the rule), the rule for each diagonal from the four
sides (`p²(ab+cd) = (ac+bd)(ad+bc)`), and Brahmagupta's area formula (`K² = (s−a)(s−b)(s−c)(s−d)`).

### And more

- **The series known as Nīlakaṇṭha's**, `π = 3 + 4/(2·3·4) − 4/(4·5·6) + ⋯`, from the series for
  π/4; since `2·3·4 = 3³ − 3`, it is term by term four times the *Yuktidīpikā*'s cube series
  (ch. II, v. 290; `series_cube`).
- **Mādhava's arctangent in his own terms**: the arc as a series in sine and cosine (from
  Mathlib's arctangent series, `Real.hasSum_arctan`, with `x = tan θ`).
- **Three Unicode encodings of Malayalam read alike**: the reader accepts a chillu written as one
  character, as consonant + candrakkala + joiner, or with a plain candrakkala, and the sine-table
  line for 7½° gives the same number in all three encodings.
- **The *Nārāyaṇīyam***: *āyurārogyasaukhyam* is Kali day 1 712 210: 28 November 1586 (Julian)
  counting the first Kali day as day 0, Sunday 27 November counting it as day 1, the date in a
  note on Whish's palm-leaf copy that the Royal Asiatic Society's catalogue gives as his.
- **Melakarta names** do not follow one rule: *Cakravākam* (16), *Divyamaṇi* (48),
  *Viśvambharī* (54), *Śyāmalāṅgī* (55), *Citrāmbarī* (66) and *Jyotisvarūpiṇī* (68) take the
  *first* consonant of a conjunct, *Sūryakāntam* (17) the last, and *Siṃhendramadhyamam* (57)
  needs its anusvāra sounded as `m` (*simha*).

## How it works

**Verses are read as sounds.** Every script is first read into one stream of consonants and
vowels ([`Script/`](Yukti/Script)). Unicode lays out Malayalam, Devanagari, Kannada and Telugu
in parallel, so one reader covers all four. Kaṭapayādi then takes the last consonant before each
vowel (Śaṅkaravarman: *miśre tūpāntyahal saṅkhyā*) and reads the digits leftward (*aṅkānāṃ
vāmato gatiḥ*). A character the reader does not know makes the reading fail instead of being
skipped; a slip that leaves valid letters (a dropped or doubled syllable) still reads, as a
different number.

**Readings are kernel-checked.** `decide +kernel` has Lean's kernel itself run our decoder on
each verse, so no compiler or runtime is trusted: "this line says 0224′50″22‴" is a theorem about
the decoder in [`Katapayadi.lean`](Yukti/Numerals/Katapayadi.lean). That decoder is our statement
of the rules (the last consonant of a conjunct, ḷa = 9, digits read leftward); where the source
prints the numbers, the readings are checked against them as well.

**Accuracy is proved against π.** The sine-table margins need π to about ten digits: the proofs
bracket each sine between partial sums of its series and use Mathlib's bounds
`3.14159265358979323846 < π < 3.14159265358979323847`.

**Two engines.** The website reads verses with a JavaScript decoder ([`website/src/lib/decoder.js`](website/src/lib/decoder.js)).
[`tools/agree.mjs`](tools/agree.mjs) runs it and the Lean decoder on every verse and on three
spoiled copies of each, in five scripts and both conjunct rules, and requires the same answer:
<!--n:readings-->13,960<!--/n--> readings, 0 disagreements. Most of those are refusals that
must match (a verse offered in the wrong script, or spoiled); <!--n:numbers-->2,706<!--/n--> give a number. It then
pastes each verse with ordinary punctuation (`।`, `॥`, a full stop) and lets the decoder detect
the script, as a visitor would: <!--n:pastes-->2,330<!--/n--> checks. The JavaScript decoder was
written from the Lean one, to the same rules, so their agreement shows that the website reads
every verse as Lean does; it is not an independent check of the rules themselves.

## Use the Lean

You need [elan](https://github.com/leanprover/elan). Mathlib comes prebuilt.

```sh
lake exe cache get    # download prebuilt Mathlib
lake build            # checks everything (about half a minute after the cache)
sh tools/audit.sh     # no sorry, no native_decide, only Lean's standard axioms
node tools/agree.mjs  # the website's decoder agrees with Lean's
```

Build and deploy the website (after `lake build`):

```sh
python3 tools/export_site_data.py   # verses and every documented theorem, from Lean
cd website && npm ci && npm run build
npx cf deploy ./dist                # Cloudflare, account and name in cloudflare.config.ts
```

Read a verse:

```lean
import Yukti
open Yukti.Katapayadi

#eval ofIAST "śrēṣṭhaṁ nāma variṣṭhānāṁ"        -- some 2245022, i.e. 224′50″22‴
#eval ofMalayalam "ശ്രേഷ്ഠം നാമ വരിഷ്ഠാനാം"      -- the same
example : ofIAST "āyurārogyasaukhyam" = some 1712210 := by decide +kernel
```

The audit greps for forbidden words, then asks Lean for the axioms of every theorem in the `Yukti` namespace (<!--n:audited-->739<!--/n-->, counting the ones Lean generates).
It was itself tested by planting a `sorry`, which it caught.

## What's in the repo

| Where | What |
|---|---|
| [`Yukti/Script`](Yukti/Script) | reading IAST, Malayalam, Devanagari, Kannada, Telugu into sounds; syllable weights for the metre (`Prosody.lean`) |
| [`Yukti/Numerals`](Yukti/Numerals) | kaṭapayādi and bhūtasaṅkhyā |
| [`Yukti/Verses`](Yukti/Verses) | the verse texts and one theorem per line (generated); the proofs that the verses give the numbers the sources print; dates and melakarta names; readings of other copies (`Witnesses.lean`, generated from `docs/witnesses.json`); proposed emendations (`Emend.lean`) |
| [`Yukti/Chandas.lean`](Yukti/Chandas.lean) | the metre of the verses |
| [`Yukti/PiVerses.lean`](Yukti/PiVerses.lean) | three values of π in verse, against π |
| [`Yukti/Madhava`](Yukti/Madhava) | the sine table, the coefficients, the series, the corrections and their *sthaulya* |
| [`Yukti/Tantrasangraha`](Yukti/Tantrasangraha) | the arcsine methods: the *Laghuvivṛti*'s table, Śaṅkara Vāriyar's iteration, Nīlakaṇṭha's rules |
| [`Yukti/Paramesvara.lean`](Yukti/Paramesvara.lean) | Parameśvara's circumradius, with Ptolemy and Brahmagupta |
| [`Yukti/Yuktibhasa`](Yukti/Yuktibhasa) | sums of powers, and Jyeṣṭhadeva's proofs of the π and sine series |
| [`Yukti/Findings.lean`](Yukti/Findings.lean) | the README's mathematical findings, restated and proved |
| [`tools/`](tools) | the verse generator, the audit and the check of what the two series proofs depend on (`Depends.lean`), the two-engine check, the export of theorems, scansions and verses for the website |
| [`website/`](website) | the Astro website, built from the data `tools/export_site_data.py` exports from Lean; deployed on Cloudflare |
| [`docs/sources.md`](docs/sources.md) | where every verse and number comes from, and what we have and have not checked |
| [`docs/witnesses.json`](docs/witnesses.json) | readings of other copies of the verses (a palm-leaf manuscript, a printed book), with who read them and whether a second reader has checked them |

## Limits

- **The verses are not checked against manuscripts, nor yet against the printed editions.** Our
  texts come from intermediaries: Wikipedia (the sine table and the short number phrases), a web
  transcription of Sarma's edition (the coefficient verses) and Krishnachandran's papers (the
  arcsine verse, *Tantrasaṅgraha* 2.14 and 2.17, the words of Mādhava's π verse);
  [`docs/sources.md`](docs/sources.md) says for each what we have and have not checked. What Lean
  checks is what the words, as given, say. A different reading in an edition or a manuscript
  could change a number.
- **What is credited to Mādhava rests on later authors.** None of his surviving works states the
  series, and his own work containing the sine table has not been found. The table, the
  coefficient verses, the π verse and the series reach us only in later works, by Nīlakaṇṭha,
  Śaṅkara Vāriyar and Jyeṣṭhadeva; this project follows the attributions to him found there and
  in modern scholarship.
- **The Malayalam is generated**, letter by letter: from the source's Devanagari where there is
  one, otherwise transliterated from the romanisation (the coefficient words, the
  *Karaṇapaddhati*'s words and the arcsine verse; on the website also *Tantrasaṅgraha* 2.14 and
  2.17), and then put in modern Malayalam spelling (chillu letters, `ം` for a final `m` and for a
  nasal before `g` or `b`, `ൗ` for the old `ൌ`). It is not copied from a Malayalam manuscript.
  Where it encodes numbers, Lean checks only that it reads alike; where it was made from the
  romanisation, that checks the reader, not the text.
- **A formal proof of an old argument is a reading of it.** Lean checks our reconstruction of
  the *Yuktibhāṣā*'s steps, not what Jyeṣṭhadeva had in mind; the step-by-step correspondence is
  set out in the docstrings, and the places where modern rigour adds something are marked.
- **Readings are marked as readings.** "The two coefficients were adjusted on purpose" and
  "21 terms comes from truncation" are explanations that fit the proved arithmetic, not
  theorems.
- **Nothing here settles history.** Who knew what first, and whether any of it reached Europe
  through Kochi, are questions for archives; there is no manuscript evidence of transmission.
- Not reviewed by a historian of mathematics. Corrections are welcome.

## What's next

- **Half-*sthaulya* bounds for the fourth and fifth corrections**, and the general pattern of the *sthaulya* Krishnachandran observes for every convergent.
- **Manuscript readings**: given variant readings of a line, which ones the mathematics allows.
- **The *Karaṇapaddhati* and *Sadratnamālā*** in full, and more of the *Tantrasaṅgraha*.

## Sources

See [`docs/sources.md`](docs/sources.md). The essential modern work is the edition and
translation of the *Yuktibhāṣā* by K. V. Sarma, with explanatory notes by K. Ramasubramanian,
M. D. Srinivas and M. S. Sriram (Springer and Hindustan Book Agency, 2008).

## About me

I'm **Sanjay Nediyara** ([@sanjaynediyara](https://github.com/sanjaynediyara)). Yukti began as a
question: could the verses and proofs of the Kerala school be checked by a computer, the way
Leanvidhan checks India's Constitution? Like Leanvidhan, it was built largely with AI (Claude, by
Anthropic) under my direction, which is why the mathematics here does not ask to be taken on
trust: every mathematical result stated is a theorem Lean checks (the few numbers that are only
computed say so), the audit shows no proof was skipped, and CI rebuilds all of it on every push.
The verse texts, dates, attributions and manuscript readings are not theorems; they rest on the
sources in [`docs/sources.md`](docs/sources.md) and [`docs/witnesses.json`](docs/witnesses.json).
Corrections, manuscript readings and ideas are welcome as
[issues](https://github.com/sanjaynediyara/yukti/issues).

## Credits

- **[Leanvidhan](https://github.com/Kuberwastaken/leanvidhan)** by Kuber Mehta showed that a
  body of Indian text can be put in Lean and asked questions. Several of this project's
  practices are borrowed from it directly: the two-engine check (`tools/agree.mjs`, a second
  implementation for the website that must agree with Lean), the axiom audit (`tools/audit.sh`),
  restating the findings as theorems in one `Findings.lean`, and testing the checker by
  spoiling its input on purpose.
- **V. N. Krishnachandran**'s papers (arXiv:2405.11144, 2405.11134, 2408.12096, 2411.08296) supplied the
  *sthaulya*, the higher corrections, the Kerala series, how Śaṅkaravarman's value was
  computed, the arcsine methods, and the romanised arcsine verse we read.
- **K. Ramasubramanian and M. S. Sriram**'s *Tantrasaṅgraha* (2011) prints the arcsine table the
  verse is compared with. The coefficient verses are those of **K. V. Sarma**'s 1977 edition of
  the *Tantrasaṅgraha* with the *Yuktidīpikā* and *Laghuvivṛti*, as transcribed at
  [sankara.net](https://sankara.net/katapayadi/transcriptions/ts-1977.html). The sine-table
  verses are taken from Wikipedia's article *Madhava's sine table*.
- **K. V. Sarma, K. Ramasubramanian, M. D. Srinivas and M. S. Sriram**'s edition of the
  *Yuktibhāṣā*, and **R. C. Gupta**'s work on Parameśvara, are what make the old arguments
  readable today.
- Built with [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4),
  which supplies the analysis underneath, including its own proofs of these series.

## Licence

Code and proofs: [Apache 2.0](LICENSE). The verses are centuries old and belong to everyone.
