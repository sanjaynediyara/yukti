import Mathlib.Data.Rat.Defs

/-!
# Mādhava's numbers, as data

The numbers below are the *decoded* values of Mādhava's verses, written as natural numbers in
**thirds of arc** (`1‴ = 1/60″ = 1/3600′`). They are plain data: nothing here is trusted.

* `Yukti.Verses.SineTable` proves that the verses, read by the kaṭapayādi decoder in
  `Yukti.Numerals.Katapayadi`, give exactly these lists, in IAST, Devanagari and Malayalam script.
* `Yukti.Madhava.SineTable` and `Yukti.Madhava.Coefficients` prove how close each number is to the
  true value.

Units. Mādhava measures a circle of circumference `21600′`, so its radius is `R = 10800/π`
arcminutes `≈ 3437′44″48.37‴`. An entry `m′ s″ t‴` is the natural number `3600 m + 60 s + t`.
-/

namespace Yukti.Madhava

/-- Mādhava's 24 R-sines (*mahājyā*), in thirds of arc. Entry `k` (counting from `0`) is
`R · sin ((k+1) · 225′)`, i.e. the angles `3¾°, 7½°, …, 90°`.
Source verses: `śreṣṭhaṃ nāma variṣṭhānāṃ …`, preserved in Nīlakaṇṭha's *Āryabhaṭīyabhāṣya* and
Śaṅkara Vāriyar's *Laghuvivṛti* (on *Tantrasaṅgraha* 2; Trivandrum Sanskrit Series 188, p. 19). -/
def sineTable : List Nat :=
  [809422, 1615378, 2414416, 3203115, 3978099, 4736047, 5473715, 6187944,
   6875675, 7533963, 8159990, 8751075, 9304686, 9818452, 10290175, 10717834,
   11099597, 11433830, 11719102, 11954190, 12138089, 12270011, 12349391, 12375888]

/-- Mādhava's radius `3437′44″48‴`, in thirds. It is the last entry of the table (`R sin 90°`). -/
def radius : Nat := 3437 * 3600 + 44 * 60 + 48

/-- The quarter circle `5400′`, in thirds. -/
def quadrant : Nat := 5400 * 3600

/-- The sine coefficients of the verse `vidvān tunnabalaḥ kavīśanicayaḥ sarvārthaśīlasthiraḥ
nirviddhāṅganarendraruṅ`, in thirds, in the order `j = 3, 5, 7, 9, 11`.
The `j`-th is meant to be `R (π/2)^j / j!`. -/
def sineCoeffs : List Nat := [7994380, 986267, 57941, 1986, 44]

/-- The coefficients of the verse beginning `stena strīpiśuna …`, in thirds, in the order
`j = 2, 4, 6, 8, 10, 12`. The `j`-th is meant to be `R (π/2)^j / j!`. The verse gives them for the
versine (*śara*, *utkramajyā*, `R − R cos`); they are also the coefficients of the cosine series,
hence the name. -/
def cosineCoeffs : List Nat := [15268140, 3139385, 258204, 11377, 312, 6]

/-- Mādhava's rule for the sine (*jyā*) of an arc `s` (in arcminutes), using the verse
coefficients: `s − (s/q)³ (c₃ − (s/q)² (c₅ − (s/q)² (c₇ − (s/q)² (c₉ − (s/q)² c₁₁))))`,
with `q = 5400′`. Coefficients are converted from thirds to arcminutes. -/
def sineRule (s : ℚ) : ℚ :=
  let c := fun i => ((sineCoeffs.getD i 0 : Nat) : ℚ) / 3600
  let q : ℚ := 5400
  let u := (s / q) ^ 2
  s - (s / q) ^ 3 * (c 0 - u * (c 1 - u * (c 2 - u * (c 3 - u * c 4))))

/-- The cosine of an arc `s` (in arcminutes) from Mādhava's second rule:
`R − (s/q)² (c₂ − (s/q)² (c₄ − … ))`, with `q = 5400′`. The verse's own rule gives the versine
(*śara*, *utkramajyā*, `R − R cos`) as `(s/q)² (c₂ − …)`; here it is subtracted from Mādhava's
radius `R = 3437′44″48‴` (`radius`, the last entry of the sine table, not a number of this verse)
to state it as a cosine. -/
def cosineRule (s : ℚ) : ℚ :=
  let c := fun i => ((cosineCoeffs.getD i 0 : Nat) : ℚ) / 3600
  let q : ℚ := 5400
  let u := (s / q) ^ 2
  (radius : ℚ) / 3600 - u * (c 0 - u * (c 1 - u * (c 2 - u * (c 3 - u * (c 4 - u * c 5)))))

end Yukti.Madhava
