# Yukti <sub>(യുക്തി)</sub>

**The Kerala school of mathematics, as proofs a computer can check.**

**Website: [yukti.sanjaynediyara.workers.dev](https://yukti.sanjaynediyara.workers.dev)**

Between about 1350 and 1600, a line of teachers and students in central Kerala found the
infinite series for π, the sine and the arctangent, two centuries before Europe; worked out how
to correct a series cut short; and wrote the reasons down, in Malayalam, in Jyeṣṭhadeva's
*Yuktibhāṣā* (c. 1530). Their numbers were written as verse, in two codes: kaṭapayādi, where
each syllable is a digit, and *bhūtasaṅkhyā*, where each word is.

*Yukti* is Malayalam and Sanskrit for "reasoning", and *Yuktibhāṣā* means "the language of
reasoning". This project puts that reasoning, and those verses, in Lean 4: it reads the verses
by machine in romanisation, Devanagari and Malayalam script, checks every number they encode
against the true value, and proves Mādhava's series for π/4 and for the sine by following
Jyeṣṭhadeva's argument.

| | |
|---|---|
| Lean | <!--n:lines-->7,557<!--/n--> lines in <!--n:files-->26<!--/n--> files; <!--n:theorems-->475<!--/n--> theorems and lemmas (including the restatements in `Findings.lean` and one theorem per verse line); 0 `sorry`; standard axioms only (<!--n:audited-->730<!--/n--> checked) |
| Verses read by machine | Mādhava's sine table (24 lines × 3 scripts), 11 coefficient words, the *Laghuvivṛti*'s arcsine table (24 entries), 3 values of π, 1 chronogram, 21 rāga names |
| Second engine | the website's JavaScript decoder agrees with Lean on <!--n:readings-->13,480<!--/n--> readings: <!--n:numbers-->2,658<!--/n--> that give a number and <!--n:refused-->10,822<!--/n--> that both refuse (wrong script, or deliberately spoiled text); and on <!--n:pastes-->2,250<!--/n--> pastes with verse punctuation where the script has to be detected |

Every finding below is restated and proved in [`Yukti/Findings.lean`](Yukti/Findings.lean); supporting
details are proved in the modules linked from each section.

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
does take from Mathlib: the arc is Mathlib's `arctan`, with the inequalities `arctan x ≤ x` and
`sin x ≤ x`, which Mathlib proves by calculus where Jyeṣṭhadeva argues from similar triangles.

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

A series cut after `n` terms can be corrected by guessing the rest. Mādhava gave three guesses,
`1/(4n)`, `n/(4n²+1)` and `(n²+1)/(4n³+5n)`. The *Yuktibhāṣā*'s test for a good guess is that
two consecutive guesses should add up to the term between them. Lean proves the bound that
follows from it ([`Correction.lean`](Yukti/Madhava/Correction.lean)), which is already in the literature
(Sarma et al. 2008, vol. I, pp. 201–207): if a correction tends to zero,
misses this by `δ(n)`, and `δ` shrinks steadily, the true error lies between `δ(n) − δ(n+1)` and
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
(1/216 000 of a degree). Read by machine in all three scripts they give the table
(`sine_verse_gives_table`; for Devanagari and Malayalam, `sine_rows_devanagari`,
`sine_rows_malayalam` and `sine_rows_are_table`), and 23 of the 24 values are the true value
rounded to the nearest third. The margins are fine: at 37½° the true value is 0.492 of a third
from the entry. The exception is R sin 15°, printed `889′45″15‴`; the true value is
`889′45″15.61‴`, so `16‴` is nearest ([`SineTable.lean`](Yukti/Madhava/SineTable.lean)).

### The sine table confirms ḷa = 9

Two lines of the table contain `ḷa` (ള). The rule numbers the letters from `ya` onward, and in
the Malayalam order of the alphabet `ḷa` comes after `ha`, which makes it 9. Lean checks this
against the table: of the ten digits `ḷa` could stand for, only 9 makes both lines give the
numbers the source prints (`lla_is_nine`), and at those two places the printed numbers are the
true sines to the nearest third (`sine_rows_are_table`, `sineTable_nearest`). (This project's
decoder first had it as 3, a variant of `la`; the table refused.)

### Two coefficients below their nearest value, one of them only just

Mādhava's rules for the sine and the versine (*śara*, `R − R cos`) of any arc use eleven
numbers, given in two verses
(*vidvāṃs tunnabalaḥ …* and *stenaḥ strīpiśunaḥ …*, as in K. V. Sarma's 1977 edition). Against
the exact radius `10800/π`, nine are the nearest third and two are below it: `44‴` for a true
`44.54‴`, and `872′3″5‴` for `872′3″5.514‴`. The second is a near-tie: on Mādhava's own rounded
radius, or computed from the verse's own previous coefficient, `…5‴` is the nearest third
(`c4_from_madhava_radius`, `c4_from_verse_c2`). With the verse's numbers the sine rule gives
Mādhava's radius `3437′44″48‴` at 90° (A. K. Bag noted this, *Indian Journal of History of
Science* 11, 1976, p. 56), and so does the versine rule, so the cosine there, the radius minus
the versine, is `0`; with the nearest thirds each misses by one
([`Coefficients.lean`](Yukti/Madhava/Coefficients.lean)). Whether `44` was chosen for that is a
reading, not a result: it is also what one gets by folding the series' neglected tail into the
last coefficient (`43.84‴`, `tail_folded`), and both true values sit close to a rounding point.
The sine rule is within three thirds of the true sine across the whole quadrant
(`sineRule_accurate`). That is a proved bound, not a sharp one: computed numerically, the error
never exceeds about `0.37‴`, reached at 90°.

### The metre checks the transcription; corrections are proposed, never applied

Sanskrit verse has strict patterns of heavy and light syllables, so a miscopied syllable often
breaks the metre. Lean scans every verse ([`Prosody.lean`](Yukti/Script/Prosody.lean),
[`Chandas.lean`](Yukti/Chandas.lean)): all 24 quarter-lines of Mādhava's sine table are
*anuṣṭubh* (21 regular, two *ma-vipulā* and one *ra-vipulā*, each with its word break where the
variant needs it), his π verse is *drutavilambita*, *Tantrasaṅgraha* 2.17 is *rathoddhatā*, and
both coefficient verses, as printed in Sarma's edition, are *śārdūlavikrīḍita*. (A bare list of
their code words, as Wikipedia gives it, does not scan: the case endings matter.) The metre flags
one place to check in our source: the last half-line of the arcsine verse has 31 morae where
*gīti* needs 30.

We never change a verse. Where a value is off, Lean finds the smallest change that would fix it
and proves no smaller one exists ([`Emend.lean`](Yukti/Verses/Emend.lean)), shown beside the text
as a proposal. Sometimes that narrows down where a discrepancy could have come from: no single
word of Mādhava's π verse can be swapped for another word-numeral in our dictionary (17 values;
none means 31) to give the nearest circumference, so a one-word copying slip does not explain it;
and the only one-digit "fix" for R sin 15° changes the first syllable of *madhyamaṁ* to one
whose consonant, alone or last in a conjunct, is *c*, *t* or *ṣ* (*cadhyamaṁ*, *tadhyamaṁ*, …),
which gives no word we know of. Neither shows what Mādhava himself computed: copying can go
wrong in other ways. And sometimes the "fix" is wrong: the coefficient 44‴ would be "corrected"
to 45‴ by one syllable, but that would break Mādhava's sine rule at 90°.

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
  verse, of the arcs that exceed their sine by 1, 2, …, 24 seconds. Read by machine from the
  romanisation, the verse's own words encode values one second higher than the printed table at
  three entries (7, 18, 23). The printed table is Ramasubramanian and Sriram's (*Tantrasaṅgraha*,
  2011, Table 2.2), reproduced in Krishnachandran's paper. The three words are exactly those that
  begin with *dh*, which is 9 and gives the units of the seconds; the printed values have 8
  there, though inside *savadhūṭīndro* (k = 9) and *mamāśādhātrī* (k = 22) they agree with 9
  (`dh_positions`). We have not seen a manuscript, so we cannot say whether the lower values go
  back further than 2011. At entries 7 and 18 the verse's value is the correctly rounded one. At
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
Ptolemy's theorem (`pq = ac + bd`), the rule for each diagonal from the four sides
(`p²(ab+cd) = (ac+bd)(ad+bc)`), and Brahmagupta's area formula (`K² = (s−a)(s−b)(s−c)(s−d)`).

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
  counting the first Kali day as day 0, Sunday 27 November counting it as day 1, the date Whish
  wrote on his palm-leaf copy.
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

**Readings are proved, not run.** `decide +kernel` makes Lean's kernel itself read each verse,
so "this line says 0224′50″22‴" is a theorem, not the output of a program we trust.

**Accuracy is proved against π.** The sine-table margins need π to about ten digits: the proofs
bracket each sine between partial sums of its series and use Mathlib's bounds
`3.14159265358979323846 < π < 3.14159265358979323847`.

**Two engines.** The website reads verses with a JavaScript decoder ([`website/src/lib/decoder.js`](website/src/lib/decoder.js)).
[`tools/agree.mjs`](tools/agree.mjs) runs it and the Lean decoder on every verse and on three
spoiled copies of each, in five scripts and both conjunct rules, and requires the same answer:
<!--n:readings-->13,480<!--/n--> readings, 0 disagreements. Most of those are refusals that
must match (a verse offered in the wrong script, or spoiled); <!--n:numbers-->2,658<!--/n--> give a number. It then
pastes each verse with ordinary punctuation (`।`, `॥`, a full stop) and lets the decoder detect
the script, as a visitor would: <!--n:pastes-->2,250<!--/n--> checks.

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

The audit greps for forbidden words, then asks Lean for the axioms of every theorem in the `Yukti` namespace (<!--n:audited-->730<!--/n-->, counting the ones Lean generates).
It was itself tested by planting a `sorry`, which it caught.

## What's in the repo

| Where | What |
|---|---|
| [`Yukti/Script`](Yukti/Script) | reading IAST, Malayalam, Devanagari, Kannada, Telugu into sounds |
| [`Yukti/Numerals`](Yukti/Numerals) | kaṭapayādi and bhūtasaṅkhyā |
| [`Yukti/Verses`](Yukti/Verses) | the verse texts (generated) and the proofs that they read as printed |
| [`Yukti/PiVerses.lean`](Yukti/PiVerses.lean) | three values of π in verse, against π |
| [`Yukti/Madhava`](Yukti/Madhava) | the sine table, the coefficients, the series, the corrections and their *sthaulya* |
| [`Yukti/Paramesvara.lean`](Yukti/Paramesvara.lean) | Parameśvara's circumradius, with Ptolemy and Brahmagupta |
| [`Yukti/Yuktibhasa`](Yukti/Yuktibhasa) | sums of powers, and Jyeṣṭhadeva's proofs of the π and sine series |
| [`Yukti/Findings.lean`](Yukti/Findings.lean) | every claim of this README, restated and proved |
| [`tools/`](tools) | the verse generator, the audit, the two-engine check, the export of theorems and verses for the website |
| [`website/`](website) | the Astro website, built from the data `tools/export_site_data.py` exports from Lean; deployed on Cloudflare |
| [`docs/sources.md`](docs/sources.md) | where every verse and number comes from |

## Limits

- **The verses are not checked against manuscripts.** They are copied from printed and online
  sources (listed in [`docs/sources.md`](docs/sources.md)). What Lean checks is what the words,
  as given, say. A different reading in a manuscript could change a number.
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
Anthropic) under my direction, which is why nothing here asks to be taken on trust: every claim is
a theorem Lean checks, the audit shows no proof was skipped, and CI rebuilds all of it on every
push. Corrections, manuscript readings and ideas are welcome as
[issues](https://github.com/sanjaynediyara/yukti/issues).

## Credits

- **[Leanvidhan](https://github.com/Kuberwastaken/leanvidhan)** by Kuber Mehta showed that a
  body of Indian text can be put in Lean and asked questions. Several of this project's
  practices are borrowed from it directly: the two-engine check (`tools/agree.mjs`, a second
  implementation for the website that must agree with Lean), the axiom audit (`tools/audit.sh`),
  restating every claim as a theorem in one `Findings.lean`, and testing the checker by
  spoiling its input on purpose.
- **V. N. Krishnachandran**'s papers (arXiv:2405.11144, 2405.11134, 2408.12096, 2411.08296) supplied the
  *sthaulya*, the higher corrections, the Kerala series and how Śaṅkaravarman's value was
  computed.
- **K. Ramasubramanian and M. S. Sriram**'s *Tantrasaṅgraha* (2011) and **K. V. Sarma**'s 1977
  edition with the *Yuktidīpikā* and *Laghuvivṛti* are the printed sources for the arcsine table
  and the coefficient verses.
- **K. V. Sarma, K. Ramasubramanian, M. D. Srinivas and M. S. Sriram**'s edition of the
  *Yuktibhāṣā*, and **R. C. Gupta**'s work on Parameśvara, are what make the old arguments
  readable today.
- Built with [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4),
  which supplies the analysis underneath, including its own proofs of these series.

## Licence

Code and proofs: [Apache 2.0](LICENSE). The verses are centuries old and belong to everyone.
