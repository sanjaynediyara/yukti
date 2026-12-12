import Mathlib
import Yukti.Verses.Text
import Yukti.Numerals.Katapayadi
import Yukti.Madhava.Data
import Yukti.Madhava.SineTable
import Yukti.Yuktibhasa.Sine

/-!
# Finding an arc from its sine: the *Tantrasaṅgraha*'s four methods

Mādhava's rules give the sine (*jyā*, ജ്യാ) of an arc. The astronomy of the Moon needs the reverse,
the arc of a given sine. Nīlakaṇṭha Somayājī's *Tantrasaṅgraha* (തന്ത്രസംഗ്രഹം, c. 1500) gives four
ways, and Śaṅkara Vāriyar's commentary *Laghuvivṛti* (ലഘുവിവൃതി) works them out. This file follows
V. N. Krishnachandran, *On the computation of the arcsin function in the Kerala school of astronomy
and mathematics*, arXiv:2411.08296 (2024), which sets out all four with their verses.
Arcs and sines are in arcminutes on Mādhava's circle of radius `R = 10800/π` (`3437′44″48‴`).

* **A table in verse** (*Laghuvivṛti* on *Tantrasaṅgraha* 2; Krishnachandran §6). For
  `k = 1, …, 24`, the sine of the arc that exceeds its sine by `k` seconds, in six lines (three
  verses) of kaṭapayādi (*lavaṇaṃ nindyaṃ kapilā gopī …*).
  - Read by machine from the romanisation (`table_verse_iast`; `table_verse_malayalam` runs the
    Malayalam reader on our transliteration of it), the verse gives 24 values; at `k = 7, 18, 23`
    they are one second higher than the printed table (`printed_differs`). Those three words are
    exactly the ones that begin with *dh*, which kaṭapayādi counts as 9; where *dh* stands inside
    a word (`k = 9, 22`) the printed values agree with the verse (`dh_words`, `dh_positions`). The
    printed table is Ramasubramanian and Sriram's (*Tantrasaṅgraha*, 2011, Table 2.2, p. 94, "as
    given in Laghu-vivṛti"), reproduced as Table 1 of Krishnachandran's paper. Whether the lower
    values go back further, to a manuscript or an earlier edition, we cannot say. The machine
    reading is ours, and so is the division of the end of the verse into its last two entries
    (`word_division`).
  - Checked against the exact relation "arc − sine = `k` seconds" (that arc exists and is unique,
    `exists_arc`), 21 of the 24 verse values are the exact sine to the nearest second
    (`table_nearest`); the other three are low by more than half a second and less than 1.2″
    (`table_low`). At `k = 7` and `18` the verse value is the nearest and the printed one is not
    (`printed_low`), but at `k = 7` the exact sine lies within one third of arc of the midpoint
    between the two (`entry7_tie`), so there the arithmetic hardly separates them and the reading
    rests on the letter. This makes precise the editors' remark that the table is
    remarkably accurate. The cube-root rule offered as its rationale, `(kR²/10)^{1/3}`, gives the
    *arc* to within 3″ (`cubic_is_arc`), as the 2011 edition computes it; read as giving the sine,
    as Krishnachandran writes it, it is over 20″ off at `k = 24` (`cubic_rule_off`). The rule is a
    rationale for the table, not necessarily how it was computed.
* **Nīlakaṇṭha's small-arc rule** (*Tantrasaṅgraha* 2.17; §4). `jyā s ≈ s − s³/(6R²)`, with error
  at most `s⁵/(120R⁴)` (`small_arc_rule`). Run backwards (*Tantrasaṅgraha* 2.37, as Śaṅkara Vāriyar
  explains it; §4.2), the arc of a small sine `m` is about `m + m³/(6R²)`: on the unit circle
  `arcsin x = x + x³/6` within `x⁵/9` for `0 ≤ x ≤ ½` (`inverse_small_arc`). This is the first
  step of the iteration below.
* **Śaṅkara Vāriyar's iteration** (§5). `Δᵢ = (m + Δᵢ₋₁)³/(6R²)`, `sᵢ = m + Δᵢ`. Lean redoes
  Krishnachandran's two worked examples of it to the third of arc (`variyar_example_one`,
  `variyar_example_two`). With `u = x²/(6R²)` the iterates are `x · gᵢ(u)`, `gᵢ₊₁ = 1 + u gᵢ³`, and
  from the seventh iterate on their first eight coefficients are `1, 1, 3, 12, 55, 273, 1428, 7752`,
  the ternary-tree numbers `(3j)!/(j!(2j+1)!)` (OEIS A001764), as Krishnachandran found
  (`variyar_coefficients`, `g_settled`, `a001764`, `a001764_exact`); every coefficient he lists is
  right (`variyar_paper_coefficients`, `variyar_s2`). The closed form he quotes for the series,
  `(2/√(3t)) sin(⅓ arcsin(3√(3t) x/2))`, citing T. Copeland's online note (2012), is the
  classical trigonometric root of the cubic `t s³ − s + x = 0`; for `x > 0` it is `x G(t x²)`,
  with `G` the generating function of A001764 in the form the OEIS gives (K. A. Penson, 2001).
  It is a root of `s = x + t s³`, the equation the iteration iterates (`variyar_closed_form`);
  that the iterates converge to this root is not proved here.
* **Nīlakaṇṭha's rule for large sines** (*Tantrasaṅgraha* 2.14; §7). Between two nearby arcs,
  `s₂ − s₁ ≈ 2R (jyā s₂ − jyā s₁)/(kojyā s₂ + kojyā s₁)`. Exactly, the right side is
  `2R tan((s₂ − s₁)/2R)` (`large_arc_identity`); for a step of `225′` the excess is between 289
  and 289½ thirds, so `4″49‴` as Krishnachandran gives it (`large_arc_error`). His worked example,
  the arc of the sine `3000′` from Mādhava's table, is reproduced (`large_arc_example`): the arc
  found, `3646′11″14‴`, has a sine within one third of `3000′` (`large_arc_example_accurate`), and
  is itself between one and two thirds above the true arc (`large_arc_example_arc`).
* **The *Yuktibhāṣā*'s circumference** (§8). In the worked example Krishnachandran attributes to
  Rāmavarma (Maru) Tampurān, for a diameter of `1400′` and starting from `22/7`, the true
  circumference is `4398′13″47‴` to the nearest third, and the computation as printed (his
  Figure 4) ends at `4398′14″24‴`, 37 thirds high (`tampuran_example`). By the figure's own
  intermediate values its correction `Δ` should be `26″34‴`, not the `26″24‴` written there; with
  it the result would be `4398′13″44‴` (`tampuran_delta`).
-/

namespace Yukti.Arcsin

open Real Finset Yukti.Katapayadi Yukti.Verses
open Yukti.Madhava (piLo piHi piLo_lt_pi pi_lt_piHi sinSum sinSum_le_sin sin_le_sinSum Rth
  Rth_mul_sin)

/-! ## 1. The lookup table in verse -/

/-- The 24 numbers of the verse as read by machine, `mmm ss` (arcminutes and seconds of the
sine). -/
def verseValues : List Nat :=
  [10543, 13311, 15226, 16746, 18043, 19202, 20209, 21120, 21947, 22738, 23458, 24152,
   24824, 25436, 26031, 26610, 27136, 27649, 28150, 28640, 29122, 29555, 30019, 30436]

/-- **The table, read from the verse.** The 24 parts of *lavaṇaṃ nindyaṃ kapilā gopī …*, read by
kaṭapayādi in romanisation, are the values `verseValues`. -/
theorem table_verse_iast : arcsinRows.map ofIAST = verseValues.map some := by
  decide +kernel

/-- The same 24 parts, transliterated into Malayalam script from the romanisation (by
`tools/gen_verses.py`), read to the same 24 numbers. This checks the Malayalam reader; it is not a
second text of the verse. -/
theorem table_verse_malayalam : arcsinRowsMalayalam.map ofMalayalam = verseValues.map some := by
  decide +kernel

/-- The 24 parts are the verse: the six lines, with spaces removed, are the 24 parts joined. -/
theorem rows_are_verse :
    (arcsinVerse.flatMap String.toList).filter (· != ' ') =
      (arcsinRows.flatMap String.toList).filter (· != ' ') := by
  decide +kernel

/-- **Three entries differ from the printed table.** The machine reading differs from the table
printed in Ramasubramanian and Sriram's edition (2011, Table 2.2) and reproduced in
Krishnachandran's paper at exactly three places, `k = 7, 18, 23`, and there the verse is one second
higher. -/
theorem printed_differs :
    (List.range 24).filter (fun i => verseValues.getD i 0 != arcsinPrinted.getD i 0) =
        [6, 17, 22] ∧
      ∀ i ∈ [6, 17, 22], verseValues.getD i 0 = arcsinPrinted.getD i 0 + 1 := by
  decide +kernel

/-- **The division of the last words is ours, and forced.** Krishnachandran's table prints the
last two entries as *dhūpo'gnīnā* and *mbutilavanagaḥ*. Read as printed these give 19 and 304363,
which cannot be sines of this table. Dividing one syllable later, *dhūpo'gnīnāmbu* and
*tilavanagaḥ*, gives 300′19″ and 304′36″, which continue the table. The division used in this
library is thus an editorial choice of ours, not the paper's. -/
theorem word_division :
    ofIAST "dhūpo'gnīnā" = some 19 ∧ ofIAST "mbutilavanagaḥ" = some 304363 ∧
      ofIAST "dhūpo'gnīnāmbu" = some 30019 ∧ ofIAST "tilavanagaḥ" = some 30436 := by
  decide +kernel

/-- Each of the three words where the readings differ (*dhāmnāṃ*, *dhāvatisarit*, *dhūpo'gnīnāmbu*)
begins with *dh*, a consonant kaṭapayādi counts as 9. Where else *dh* stands, and what the printed
table has there, is `dh_positions`. -/
theorem dh_words : ∀ i ∈ [6, 17, 22],
    (Script.iast (arcsinRows.getD i "")).bind List.head? = some (Tok.cons .dh) := by
  decide +kernel

/-- **Where *dh* stands.** The words that begin with *dh* are exactly the three where the readings
differ (`k = 7, 18, 23`). There *dh* gives the units of the seconds, and the printed values are one
lower (`printed_differs`). *dh* also stands inside two other words, *savadhūṭīndro* (`k = 9`) and
*mamāśādhātrī* (`k = 22`), and there the printed values agree with the verse, that is, with
*dh* = 9. -/
theorem dh_positions :
    (List.range 24).filter (fun i =>
        (Script.iast (arcsinRows.getD i "")).bind List.head? = some (Tok.cons .dh)) = [6, 17, 22] ∧
      (List.range 24).filter (fun i =>
        Tok.cons .dh ∈ (Script.iast (arcsinRows.getD i "")).getD []) = [6, 8, 17, 21, 22] ∧
      ∀ i ∈ [8, 21], verseValues.getD i 0 = arcsinPrinted.getD i 0 := by
  decide +kernel

/-! ## 2. Nīlakaṇṭha's small-arc rule -/

/-- **The sine of a small arc** (*Tantrasaṅgraha* 2.17): `jyā s = s − s³/(6R²)` within
`s⁵/(120R⁴)`, for every radius `R > 0` and arc `s ≥ 0`. -/
theorem small_arc_rule {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    |R * sin (s / R) - (s - s ^ 3 / (6 * R ^ 2))| ≤ s ^ 5 / (120 * R ^ 4) := by
  have hu : 0 ≤ s / R := div_nonneg hs hR.le
  have h := Yukti.Yuktibhasa.sine_error 2 (by norm_num) hu
  have hp : Yukti.Yuktibhasa.sinePartial 2 (s / R) = s / R - (s / R) ^ 3 / 6 := by
    simp [Yukti.Yuktibhasa.sinePartial, Finset.sum_range_succ, Nat.factorial]; ring
  rw [hp] at h
  have hR' : R ≠ 0 := hR.ne'
  have key : R * sin (s / R) - (s - s ^ 3 / (6 * R ^ 2)) =
      R * (sin (s / R) - (s / R - (s / R) ^ 3 / 6)) := by field_simp
  rw [key, abs_mul, abs_of_pos hR]
  calc R * |sin (s / R) - (s / R - (s / R) ^ 3 / 6)|
      ≤ R * ((s / R) ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ)) := by gcongr
    _ = s ^ 5 / (120 * R ^ 4) := by
        norm_num [Nat.factorial]; field_simp

/-! ## 3. Śaṅkara Vāriyar's iteration -/

/-- Mādhava's radius `3437′44″48‴`, in thirds. -/
def rr : Nat := 12375888

/-- Round `n/d` to the nearest whole number, as the worked examples do. -/
def rnd (n d : Nat) : Nat := (2 * n + d) / (2 * d)

/-- One step: `Δ ↦ round((m + Δ)³ / (6r²))`. -/
def variyarStep (m Δ : Nat) : Nat := rnd ((m + Δ) ^ 3) (6 * rr ^ 2)

/-- `Δᵢ`, starting from `Δ₀ = 0`. -/
def variyar (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => variyarStep m (variyar m i)

/-- **First worked example of Vāriyar's iteration** (Krishnachandran §5.2.1): from
`m = 224′50″22‴` (Mādhava's first sine), the corrections are `577‴, 578‴, 578‴`, and the arc is
`810000‴ = 225′` exactly. -/
theorem variyar_example_one :
    [variyar 809422 1, variyar 809422 2, variyar 809422 3] = [577, 578, 578] ∧
      809422 + variyar 809422 3 = 225 * 3600 := by
  decide

/-- **Second worked example of Vāriyar's iteration** (Krishnachandran §5.2.2): from
`m = 448′42″58‴` (Mādhava's second sine), the corrections are `4587‴, 4626‴, 4626‴`, and the arc
comes out `450′0″4‴`, four thirds above the true `450′`. -/
theorem variyar_example_two :
    [variyar 1615378 1, variyar 1615378 2, variyar 1615378 3] = [4587, 4626, 4626] ∧
      1615378 + variyar 1615378 3 = 450 * 3600 + 4 := by
  decide

/-- Truncated product of two coefficient lists, keeping the first `N` coefficients. -/
def pmul (N : Nat) (a b : List Nat) : List Nat :=
  (List.range N).map fun n => ((List.range (n + 1)).map fun i => a.getD i 0 * b.getD (n - i) 0).sum

/-- The iterates in `u = x²/(6R²)`, first `8` coefficients: `g₀ = 1`, `gᵢ₊₁ = 1 + u gᵢ³`
(so that `sᵢ = x · gᵢ(u)`). -/
def g : Nat → List Nat
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0]
  | i + 1 => (1 :: pmul 8 (pmul 8 (g i) (g i)) (g i)).take 8

/-- The ternary-tree numbers, OEIS A001764. -/
def a001764List : List Nat := [1, 1, 3, 12, 55, 273, 1428, 7752]

/-- The eight numbers of `a001764List` are the ternary-tree numbers `(3j)!/(j!(2j+1)!)` for
`j = 0, …, 7`. (The division here is on whole numbers; that it is exact is `a001764_exact`.) -/
theorem a001764 : ∀ j < 8,
    a001764List.getD j 0 = (3 * j).factorial / (j.factorial * (2 * j + 1).factorial) := by
  decide

/-- The division in `a001764` is exact: each of the eight numbers, times `j!(2j+1)!`, is `(3j)!`. -/
theorem a001764_exact : ∀ j < 8,
    a001764List.getD j 0 * (j.factorial * (2 * j + 1).factorial) = (3 * j).factorial := by
  decide

/-- **The iteration's coefficients settle to A001764** (Krishnachandran §5.3): for `i ≤ 7` the
`i`-th iterate has the first `i + 1` coefficients right (at `i = 8` the clause adds nothing, since
eight coefficients are kept), and the 7th and 8th iterates have all eight,
`1, 1, 3, 12, 55, 273, 1428, 7752`. That every later iterate has them too is `g_settled`. -/
theorem variyar_coefficients :
    (∀ i ≤ 8, (g i).take (i + 1) = a001764List.take (i + 1)) ∧ g 7 = a001764List ∧
      g 8 = a001764List := by
  decide

/-- **From the 7th iterate on, the eight coefficients no longer change**: `gᵢ` is
`1, 1, 3, 12, 55, 273, 1428, 7752` for every `i ≥ 7`. -/
theorem g_settled : ∀ i, 7 ≤ i → g i = a001764List := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    show (1 :: pmul 8 (pmul 8 (g n) (g n)) (g n)).take 8 = _
    rw [ih]; decide

/-- In the coefficient-list model `g` (`sᵢ = x · gᵢ(t x²)`, with Krishnachandran's `t = 1/(6R²)`),
every coefficient he lists for the iterates (arXiv:2411.08296, §5.3) is right: `g₂` gives
`s₂ = x + t x³ + 3t²x⁵ + 3t³x⁷ + t⁴x⁹` exactly (stated directly in `variyar_s2`), and
`s₃, …, s₆` begin as he prints them. -/
theorem variyar_paper_coefficients :
    g 2 = [1, 1, 3, 3, 1, 0, 0, 0] ∧ (g 3).take 7 = [1, 1, 3, 12, 28, 57, 96] ∧
      (g 4).take 7 = [1, 1, 3, 12, 55, 192, 618] ∧ (g 5).take 7 = [1, 1, 3, 12, 55, 273, 1185] ∧
      (g 6).take 7 = [1, 1, 3, 12, 55, 273, 1428] := by
  decide

/-- `s₂` directly: two steps of `s ↦ x + t s³` from `s₀ = x` give exactly
`x + t x³ + 3t²x⁵ + 3t³x⁷ + t⁴x⁹`, in any commutative ring. -/
theorem variyar_s2 {α : Type*} [CommRing α] (x t : α) :
    x + t * (x + t * x ^ 3) ^ 3 =
      x + t * x ^ 3 + 3 * t ^ 2 * x ^ 5 + 3 * t ^ 3 * x ^ 7 + t ^ 4 * x ^ 9 := by
  ring

/-- **The closed form** (quoted by Krishnachandran, §5.3, from T. Copeland, 2012):
`s = (2/√(3t)) · sin(⅓ · arcsin(3√(3t) x/2))` solves `s = x + t s³`, the equation Vāriyar's
iteration is iterating. -/
theorem variyar_closed_form {t x : ℝ} (ht : 0 < t) (hy : |3 * √(3 * t) * x / 2| ≤ 1) :
    2 / √(3 * t) * sin (arcsin (3 * √(3 * t) * x / 2) / 3) =
      x + t * (2 / √(3 * t) * sin (arcsin (3 * √(3 * t) * x / 2) / 3)) ^ 3 := by
  set q := √(3 * t) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hq2 : q ^ 2 = 3 * t := Real.sq_sqrt (by linarith)
  set y := 3 * q * x / 2 with hy'
  have hy1 := abs_le.mp hy
  set φ := arcsin y / 3 with hφ
  have h3 : sin (3 * φ) = y := by
    rw [hφ, show 3 * (arcsin y / 3) = arcsin y by ring, Real.sin_arcsin hy1.1 hy1.2]
  rw [Real.sin_three_mul] at h3
  set S := sin φ
  have hx : x = 2 * y / (3 * q) := by rw [hy']; field_simp
  rw [hx, ← h3]
  have ht' : t = q ^ 2 / 3 := by linarith
  rw [ht']
  field_simp
  ring

/-! ## 4. Nīlakaṇṭha's rule for large sines -/

/-- **The rule is a tangent.** *Tantrasaṅgraha* 2.14: divide the sum of the cosines (*koṭi*) by
the difference of the sines to get the *cheda*, and twice the radius over the *cheda* is the
difference of the arcs. Exactly, that quantity is `2R tan((θ₂ − θ₁)/2)`, so it approximates the
arc difference `R(θ₂ − θ₁)` because `tan x ≈ x` for small `x`. -/
theorem large_arc_identity (R θ₁ θ₂ : ℝ) (h : cos θ₂ + cos θ₁ ≠ 0) :
    2 * R / ((cos θ₂ + cos θ₁) / (sin θ₂ - sin θ₁)) = 2 * R * tan ((θ₂ - θ₁) / 2) := by
  rw [Real.sin_sub_sin, Real.cos_add_cos] at *
  rw [Real.tan_eq_sin_div_cos]
  have hc1 : cos ((θ₂ + θ₁) / 2) ≠ 0 := by intro h0; apply h; rw [h0]; ring
  have hc2 : cos ((θ₂ - θ₁) / 2) ≠ 0 := by intro h0; apply h; rw [h0]; ring
  by_cases hs : sin ((θ₂ - θ₁) / 2) = 0
  · simp [hs]
  · field_simp

/-- **The rule's error for a step of `225′`.** With Mādhava's radius `r = 3437′44″48‴` and a step of
`225′` (one step of his sine table), the excess `2r tan(225′/2r) − 225′` is between 289 and
289½ thirds, so `4″49‴` both cut down and rounded to the third, as Krishnachandran gives it. -/
theorem large_arc_error :
    289 < 24751776 * tan ((810000 / 24751776 : ℚ) : ℝ) - 810000 ∧
      24751776 * tan ((810000 / 24751776 : ℚ) : ℝ) - 810000 < 289 + 1 / 2 := by
  -- rational brackets: sin between two partial sums, cos within `x⁴·5/96` of `1 − x²/2`
  have k1 : (289 : ℚ) < 24751776 * (sinSum (2 * 1) (810000 / 24751776) /
      (1 - (810000 / 24751776 : ℚ) ^ 2 / 2 + (810000 / 24751776 : ℚ) ^ 4 * (5 / 96))) - 810000 := by
    decide +kernel
  have k2 : 24751776 * (sinSum (2 * 1 + 1) (810000 / 24751776) /
      (1 - (810000 / 24751776 : ℚ) ^ 2 / 2 - (810000 / 24751776 : ℚ) ^ 4 * (5 / 96))) - 810000 <
      (289 + 1 / 2 : ℚ) := by
    decide +kernel
  generalize hxq : (810000 / 24751776 : ℚ) = xq at k1 k2 ⊢
  have hx0 : (0 : ℝ) ≤ (xq : ℝ) := by rw [← hxq]; push_cast; norm_num
  have hx01 : (xq : ℝ) ≤ 1 / 10 := by rw [← hxq]; push_cast; norm_num
  have hx2 : (xq : ℝ) ≤ 2 := by linarith
  have hx1 : |(xq : ℝ)| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have sLo := sinSum_le_sin hx0 hx2 1
  have sHi := sin_le_sinSum hx0 hx2 1
  have cb := Real.cos_bound hx1
  rw [abs_of_nonneg hx0] at cb
  set cHi : ℚ := 1 - xq ^ 2 / 2 + xq ^ 4 * (5 / 96) with hcHi
  set cLo : ℚ := 1 - xq ^ 2 / 2 - xq ^ 4 * (5 / 96) with hcLo
  have ecHi : ((cHi : ℚ) : ℝ) = 1 - (xq : ℝ) ^ 2 / 2 + (xq : ℝ) ^ 4 * (5 / 96) := by
    rw [hcHi]; push_cast; ring
  have ecLo : ((cLo : ℚ) : ℝ) = 1 - (xq : ℝ) ^ 2 / 2 - (xq : ℝ) ^ 4 * (5 / 96) := by
    rw [hcLo]; push_cast; ring
  have cosLo : (cLo : ℝ) ≤ cos xq := by rw [ecLo]; linarith [(abs_le.mp cb).1]
  have cosHi : cos xq ≤ (cHi : ℝ) := by rw [ecHi]; linarith [(abs_le.mp cb).2]
  have hc0 : (0 : ℝ) < (cLo : ℝ) := by
    rw [ecLo]; nlinarith [pow_le_pow_left₀ hx0 hx01 2, pow_le_pow_left₀ hx0 hx01 4]
  have hcos : 0 < cos (xq : ℝ) := lt_of_lt_of_le hc0 cosLo
  have hs0 : (0 : ℝ) < ((sinSum (2 * 1) xq : ℚ) : ℝ) := by
    have : (0 : ℚ) < sinSum (2 * 1) xq := by rw [← hxq]; decide +kernel
    exact_mod_cast this
  have k1' : (289 : ℝ) < 24751776 * (((sinSum (2 * 1) xq : ℚ) : ℝ) / (cHi : ℝ)) - 810000 := by
    exact_mod_cast k1
  have k2' : 24751776 * (((sinSum (2 * 1 + 1) xq : ℚ) : ℝ) / (cLo : ℝ)) - 810000 <
      (289 + 1 / 2 : ℝ) := by
    have := Rat.cast_lt (K := ℝ) |>.mpr k2
    push_cast at this; linarith
  rw [Real.tan_eq_sin_div_cos]
  have tLo : ((sinSum (2 * 1) xq : ℚ) : ℝ) / (cHi : ℝ) ≤ sin xq / cos xq :=
    div_le_div₀ (by linarith) sLo hcos cosHi
  have tHi : sin xq / cos xq ≤ ((sinSum (2 * 1 + 1) xq : ℚ) : ℝ) / (cLo : ℝ) :=
    div_le_div₀ (by linarith) sHi hc0 cosLo
  constructor <;> nlinarith

/-- **Krishnachandran's worked example** (§7.4): the arc whose sine is `3000′`. The cosine
`√(r² − m²)` rounds to `6043393‴`; Mādhava's table gives the sine of `3600′` as `10717834‴` and its
cosine (the sine of `1800′`) as `6187944‴`; the rule gives the extra arc `166274‴`, so the arc is
`3646′11″14‴`. -/
theorem large_arc_example :
    (2 * 6043393 - 1) ^ 2 ≤ 4 * (rr ^ 2 - 10800000 ^ 2) ∧
      4 * (rr ^ 2 - 10800000 ^ 2) < (2 * 6043393 + 1) ^ 2 ∧
      Yukti.Madhava.sineTable.getD 15 0 = 10717834 ∧ Yukti.Madhava.sineTable.getD 7 0 = 6187944 ∧
      rnd (2 * rr * (10800000 - 10717834)) (6043393 + 6187944) = 166274 ∧
      3600 * 3600 + 166274 = 3646 * 3600 + 11 * 60 + 14 := by
  decide

/-- **Its sine is within a third of `3000′`.** The true sine of `3646′11″14‴` (on the circle of
radius `10800/π`) is within one third of arc of `3000′`. The arc itself is a little further off:
between one and two thirds above the true arc (`large_arc_example_arc`). -/
theorem large_arc_example_accurate :
    |Rth * sin (13126274 * π / 38880000) - 10800000| < 1 := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpi0 : 0 < π := Real.pi_pos
  set x : ℝ := 13126274 * π / 38880000 with hx
  set xl : ℚ := 13126274 * piLo / 38880000 with hxl
  set xh : ℚ := 13126274 * piHi / 38880000 with hxh
  have exl : (xl : ℝ) = 13126274 * (piLo : ℝ) / 38880000 := by rw [hxl]; push_cast; ring
  have exh : (xh : ℝ) = 13126274 * (piHi : ℝ) / 38880000 := by rw [hxh]; push_cast; ring
  have hloq : (3 : ℝ) ≤ piLo := by simp only [piLo]; norm_num
  have hhiq : (piHi : ℝ) ≤ 16 / 5 := by simp only [piHi]; norm_num
  have l0 : (0 : ℝ) ≤ xl := by rw [exl]; positivity
  have l2 : (xl : ℝ) ≤ 2 := by rw [exl]; nlinarith
  have h0 : (0 : ℝ) ≤ xh := by rw [exh]; nlinarith
  have h2 : (xh : ℝ) ≤ 2 := by rw [exh]; nlinarith
  have hsl := sinSum_le_sin l0 l2 4
  have hsh := sin_le_sinSum h0 h2 4
  have m1 : sin (xl : ℝ) ≤ sin x := Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith)
    (by rw [hx]; nlinarith) (by rw [exl, hx]; gcongr)
  have m2 : sin x ≤ sin (xh : ℝ) := Real.sin_le_sin_of_le_of_le_pi_div_two (by rw [hx]; nlinarith)
    (by rw [exh]; nlinarith) (by rw [exh, hx]; gcongr)
  have hsx : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hx]; nlinarith)
  rw [Rth_mul_sin, abs_lt]
  have c1 : (10800000 - 1 : ℚ) < 38880000 * sinSum (2 * 4) xl / piHi := by
    rw [hxl]; decide +kernel
  have c2 : 38880000 * sinSum (2 * 4 + 1) xh / piLo < (10800000 + 1 : ℚ) := by
    rw [hxh]; decide +kernel
  have c1' : (10800000 - 1 : ℝ) < 38880000 * ((sinSum (2 * 4) xl : ℚ) : ℝ) / (piHi : ℝ) := by
    exact_mod_cast c1
  have c2' : 38880000 * ((sinSum (2 * 4 + 1) xh : ℚ) : ℝ) / (piLo : ℝ) < (10800000 + 1 : ℝ) := by
    exact_mod_cast c2
  constructor
  · have : 38880000 * ((sinSum (2 * 4) xl : ℚ) : ℝ) / (piHi : ℝ) ≤ 38880000 * sin x / π := by
      calc 38880000 * ((sinSum (2 * 4) xl : ℚ) : ℝ) / (piHi : ℝ)
          ≤ 38880000 * sin x / (piHi : ℝ) := by gcongr; all_goals linarith
        _ ≤ 38880000 * sin x / π := by gcongr
    linarith
  · have : 38880000 * sin x / π ≤ 38880000 * ((sinSum (2 * 4 + 1) xh : ℚ) : ℝ) / (piLo : ℝ) := by
      calc 38880000 * sin x / π ≤ 38880000 * sin x / (piLo : ℝ) := by gcongr
        _ ≤ 38880000 * ((sinSum (2 * 4 + 1) xh : ℚ) : ℝ) / (piLo : ℝ) := by
          gcongr; linarith
    linarith

/-- Rational brackets for `Rth · sin(aπ/38880000)`, the sine (in thirds) of an arc of `a` thirds,
for `0 ≤ a ≤ 19000000` (arcs up to about `88°`). -/
theorem rthSin_bounds {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 19000000) :
    ((38880000 * sinSum (2 * 4) (a * piLo / 38880000) / piHi : ℚ) : ℝ) ≤
        Rth * sin (a * π / 38880000) ∧
      Rth * sin (a * π / 38880000) ≤
        ((38880000 * sinSum (2 * 4 + 1) (a * piHi / 38880000) / piLo : ℚ) : ℝ) := by
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpi0 : 0 < π := Real.pi_pos
  have hpi2 := Real.pi_gt_d2
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast h0
  have ha1 : (a : ℝ) ≤ 19000000 := by exact_mod_cast h1
  set x : ℝ := a * π / 38880000 with hx
  have exl : (((a * piLo / 38880000 : ℚ)) : ℝ) = a * (piLo : ℝ) / 38880000 := by push_cast; ring
  have exh : (((a * piHi / 38880000 : ℚ)) : ℝ) = a * (piHi : ℝ) / 38880000 := by push_cast; ring
  have hloq : (3 : ℝ) ≤ piLo := by simp only [piLo]; norm_num
  have hhiq : (piHi : ℝ) ≤ 16 / 5 := by simp only [piHi]; norm_num
  have ahi : (a : ℝ) * piHi ≤ 19000000 * (16 / 5) := by
    have : (0 : ℝ) ≤ piHi := by linarith
    nlinarith
  have l0 : (0 : ℝ) ≤ ((a * piLo / 38880000 : ℚ) : ℝ) := by rw [exl]; positivity
  have l2 : ((a * piLo / 38880000 : ℚ) : ℝ) ≤ 2 := by rw [exl]; nlinarith
  have h0' : (0 : ℝ) ≤ ((a * piHi / 38880000 : ℚ) : ℝ) := by rw [exh]; nlinarith
  have h2 : ((a * piHi / 38880000 : ℚ) : ℝ) ≤ 2 := by rw [exh]; nlinarith
  have hsl := sinSum_le_sin l0 l2 4
  have hsh := sin_le_sinSum h0' h2 4
  have m1 : sin ((a * piLo / 38880000 : ℚ) : ℝ) ≤ sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by rw [hx]; nlinarith)
      (by rw [exl, hx]; gcongr)
  have m2 : sin x ≤ sin ((a * piHi / 38880000 : ℚ) : ℝ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by rw [hx]; nlinarith) (by rw [exh]; linarith)
      (by rw [exh, hx]; gcongr)
  have hsx : 0 ≤ sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hx]; nlinarith)
  rw [Rth_mul_sin]
  push_cast
  constructor
  · calc 38880000 * ((sinSum (2 * 4) (a * piLo / 38880000) : ℚ) : ℝ) / (piHi : ℝ)
        ≤ 38880000 * sin x / (piHi : ℝ) := by gcongr; all_goals push_cast at hsl m1 ⊢; linarith
      _ ≤ 38880000 * sin x / π := by gcongr
  · calc 38880000 * sin x / π ≤ 38880000 * sin x / (piLo : ℝ) := by gcongr
      _ ≤ 38880000 * ((sinSum (2 * 4 + 1) (a * piHi / 38880000) : ℚ) : ℝ) / (piLo : ℝ) := by
        gcongr; push_cast at hsh m2 ⊢; linarith

/-- **The arc found is between one and two thirds too long.** The true arc whose sine is `3000′`
lies between `13126272‴` and `13126273‴` (`3646′11″12‴` and `3646′11″13‴`): the first has a sine
below `3000′`, the second one above. So the rule's `3646′11″14‴` is between one and two thirds above
the true arc; its sine is closer, within one third of `3000′` (`large_arc_example_accurate`),
because the sine there grows only about half as fast as the arc. -/
theorem large_arc_example_arc :
    Rth * sin (13126272 * π / 38880000) < 10800000 ∧
      10800000 < Rth * sin (13126273 * π / 38880000) := by
  have c1 : 38880000 * sinSum (2 * 4 + 1) (13126272 * piHi / 38880000) / piLo <
      (10800000 : ℚ) := by
    decide +kernel
  have c2 : (10800000 : ℚ) <
      38880000 * sinSum (2 * 4) (13126273 * piLo / 38880000) / piHi := by
    decide +kernel
  have b1 := (rthSin_bounds (a := 13126272) (by norm_num) (by norm_num)).2
  have b2 := (rthSin_bounds (a := 13126273) (by norm_num) (by norm_num)).1
  have c1' : ((38880000 * sinSum (2 * 4 + 1) (13126272 * piHi / 38880000) / piLo : ℚ) : ℝ) <
      10800000 := by exact_mod_cast c1
  have c2' : (10800000 : ℝ) <
      ((38880000 * sinSum (2 * 4) (13126273 * piLo / 38880000) / piHi : ℚ) : ℝ) := by
    exact_mod_cast c2
  push_cast at b1 b2 c1' c2'
  constructor <;> linarith

/-! ## 5. How accurate is the table? -/

/-- Mādhava's radius `R = 10800/π`, in arcminutes. -/
noncomputable def R : ℝ := 10800 / π

/-- `h s = s − R sin(s/R)`: by how much the arc `s` exceeds its sine (all in arcminutes). An entry
of the table is the sine `m` of the arc `s` with `h s = k″ = k/60′`. -/
noncomputable def h (s : ℝ) : ℝ := s - R * sin (s / R)

theorem R_pos : 0 < R := div_pos (by norm_num) Real.pi_pos

theorem R_gt : 3000 < R := by
  unfold R; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d2]

/-- `h` is strictly increasing (on the range of the table and well beyond): the bigger the arc,
the more it exceeds its sine. -/
theorem h_strictMono {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ < s₂) (h2 : s₂ ≤ 6000) :
    h s₁ < h s₂ := by
  unfold h
  have hR := R_pos
  have hR3 := R_gt
  have hlt : s₁ / R < s₂ / R := div_lt_div_of_pos_right h12 hR
  set d := (s₂ / R - s₁ / R) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 1 := by
    rw [hd, ← sub_div, div_div, div_le_one (by positivity)]; linarith
  have hsd : 0 ≤ sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_gt_three])
  have hsl := Real.sin_lt hd0
  have hc := Real.cos_le_one ((s₂ / R + s₁ / R) / 2)
  have hss := Real.sin_sub_sin (s₂ / R) (s₁ / R)
  rw [← hd] at hss
  have key : sin (s₂ / R) - sin (s₁ / R) < s₂ / R - s₁ / R := by
    rw [hss]; nlinarith [mul_le_mul_of_nonneg_left hc hsd]
  have e1 : R * (s₁ / R) = s₁ := by field_simp
  have e2 : R * (s₂ / R) = s₂ := by field_simp
  have := mul_lt_mul_of_pos_left key hR
  rw [mul_sub, mul_sub, e1, e2] at this
  linarith

/-- **The arc of each entry exists and is unique.** For every excess `K` from `0` to `2400′` (so for
each `k″`, `k = 1, …, 24`) there is exactly one arc `s` in `[0, 6000′]` that exceeds its sine by
`K`. The theorems below are stated for that arc. -/
theorem exists_arc {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 2400) :
    ∃! s, 0 ≤ s ∧ s ≤ 6000 ∧ h s = K := by
  have hc : Continuous h := by unfold h; fun_prop
  have h0 : h 0 = 0 := by simp [h]
  have h6 : 2400 ≤ h 6000 := by
    have hR : R ≤ 3600 := by
      unfold R; rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have := Real.sin_le_one (6000 / R)
    have hR0 := R_pos
    unfold h; nlinarith
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 6000) hc.continuousOn
      (show K ∈ Set.Icc (h 0) (h 6000) by rw [h0]; exact ⟨hK0, by linarith⟩)
  refine ⟨s, ⟨hs0, hs1, hs⟩, fun t ⟨ht0, ht1, ht⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h_strictMono ht0 hlt hs1; linarith
  · have := h_strictMono hs0 hlt ht1; linarith

/-- A rational lower bound for `h s` (arcminutes), from `sin x ≤ x − x³/6 + x⁵/120`. -/
def hLowQ (s : ℚ) : ℚ :=
  s ^ 3 * piLo ^ 2 / (6 * 10800 ^ 2) - s ^ 5 * piHi ^ 4 / (120 * 10800 ^ 4)

/-- A rational upper bound for `h s`, from `sin x ≥ x − x³/6 + x⁵/120 − x⁷/5040`. -/
def hUpQ (s : ℚ) : ℚ :=
  s ^ 3 * piHi ^ 2 / (6 * 10800 ^ 2) - s ^ 5 * piLo ^ 4 / (120 * 10800 ^ 4) +
    s ^ 7 * piHi ^ 6 / (5040 * 10800 ^ 6)

theorem sin_le_three {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := Antitone.tendsto_le_alternating_series (Yukti.Madhava.tendsto_sin_sum x)
    (Yukti.Madhava.sin_term_antitone h0 h2) 1
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

theorem four_le_sin {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := Antitone.alternating_series_le_tendsto (Yukti.Madhava.tendsto_sin_sum x)
    (Yukti.Madhava.sin_term_antitone h0 h2) 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

theorem R_mul_pow (s : ℝ) (n : ℕ) : R * (s / R) ^ (n + 1) = s ^ (n + 1) * π ^ n / 10800 ^ n := by
  unfold R
  have hp := Real.pi_pos.ne'
  rw [show s / (10800 / π) = s * π / 10800 by field_simp, div_pow, mul_pow, pow_succ π]
  field_simp
  ring

theorem h_ge (s : ℚ) (h0 : 0 ≤ (s : ℝ)) (h1 : (s : ℝ) ≤ 6000) : (hLowQ s : ℝ) ≤ h s := by
  have hR := R_pos
  have hR3 := R_gt
  have x0 : 0 ≤ (s : ℝ) / R := div_nonneg h0 hR.le
  have x2 : (s : ℝ) / R ≤ 2 := by rw [div_le_iff₀ hR]; linarith
  have hs := sin_le_three x0 x2
  have hRs := mul_le_mul_of_nonneg_left hs hR.le
  have e1 : R * ((s : ℝ) / R) = s := by field_simp
  have e3 := R_mul_pow (s : ℝ) 2
  have e5 := R_mul_pow (s : ℝ) 4
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpi0 : 0 < π := Real.pi_pos
  have hloq : (0 : ℝ) ≤ piLo := by simp only [piLo]; norm_num
  have p2 : (piLo : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ hloq hlo.le 2
  have p4 : π ^ 4 ≤ (piHi : ℝ) ^ 4 := pow_le_pow_left₀ hpi0.le hhi.le 4
  have s3 : 0 ≤ (s : ℝ) ^ 3 := pow_nonneg h0 3
  have s5 : 0 ≤ (s : ℝ) ^ 5 := pow_nonneg h0 5
  have q1 := mul_le_mul_of_nonneg_left p2 s3
  have q2 := mul_le_mul_of_nonneg_left p4 s5
  unfold h; simp only [hLowQ]; push_cast
  have expand : R * ((s : ℝ) / R - ((s : ℝ) / R) ^ 3 / 6 + ((s : ℝ) / R) ^ 5 / 120) =
      s - (s : ℝ) ^ 3 * π ^ 2 / 10800 ^ 2 / 6 + (s : ℝ) ^ 5 * π ^ 4 / 10800 ^ 4 / 120 := by
    rw [mul_add, mul_sub, e1, mul_div_assoc', mul_div_assoc', e3, e5]
  rw [expand] at hRs
  have : (s : ℝ) ^ 3 * (piLo : ℝ) ^ 2 / (6 * 10800 ^ 2) ≤ (s : ℝ) ^ 3 * π ^ 2 / 10800 ^ 2 / 6 := by
    rw [div_div, mul_comm (10800 ^ 2 : ℝ) 6]; gcongr
  have : (s : ℝ) ^ 5 * π ^ 4 / 10800 ^ 4 / 120 ≤
      (s : ℝ) ^ 5 * (piHi : ℝ) ^ 4 / (120 * 10800 ^ 4) := by
    rw [div_div, mul_comm (10800 ^ 4 : ℝ) 120]; gcongr
  linarith

theorem h_le (s : ℚ) (h0 : 0 ≤ (s : ℝ)) (h1 : (s : ℝ) ≤ 6000) : h s ≤ (hUpQ s : ℝ) := by
  have hR := R_pos
  have hR3 := R_gt
  have x0 : 0 ≤ (s : ℝ) / R := div_nonneg h0 hR.le
  have x2 : (s : ℝ) / R ≤ 2 := by rw [div_le_iff₀ hR]; linarith
  have hs := four_le_sin x0 x2
  have hRs := mul_le_mul_of_nonneg_left hs hR.le
  have e1 : R * ((s : ℝ) / R) = s := by field_simp
  have e3 := R_mul_pow (s : ℝ) 2
  have e5 := R_mul_pow (s : ℝ) 4
  have e7 := R_mul_pow (s : ℝ) 6
  have hlo := piLo_lt_pi
  have hhi := pi_lt_piHi
  have hpi0 : 0 < π := Real.pi_pos
  have hloq : (0 : ℝ) ≤ piLo := by simp only [piLo]; norm_num
  have p2 : π ^ 2 ≤ (piHi : ℝ) ^ 2 := pow_le_pow_left₀ hpi0.le hhi.le 2
  have p4 : (piLo : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ hloq hlo.le 4
  have p6 : π ^ 6 ≤ (piHi : ℝ) ^ 6 := pow_le_pow_left₀ hpi0.le hhi.le 6
  have s3 : 0 ≤ (s : ℝ) ^ 3 := pow_nonneg h0 3
  have s5 : 0 ≤ (s : ℝ) ^ 5 := pow_nonneg h0 5
  have s7 : 0 ≤ (s : ℝ) ^ 7 := pow_nonneg h0 7
  unfold h; simp only [hUpQ]; push_cast
  have expand : R * ((s : ℝ) / R - ((s : ℝ) / R) ^ 3 / 6 + ((s : ℝ) / R) ^ 5 / 120 -
      ((s : ℝ) / R) ^ 7 / 5040) =
      s - (s : ℝ) ^ 3 * π ^ 2 / 10800 ^ 2 / 6 + (s : ℝ) ^ 5 * π ^ 4 / 10800 ^ 4 / 120 -
        (s : ℝ) ^ 7 * π ^ 6 / 10800 ^ 6 / 5040 := by
    rw [mul_sub, mul_add, mul_sub, e1, mul_div_assoc', mul_div_assoc', mul_div_assoc', e3, e5, e7]
  rw [expand] at hRs
  have : (s : ℝ) ^ 3 * π ^ 2 / 10800 ^ 2 / 6 ≤ (s : ℝ) ^ 3 * (piHi : ℝ) ^ 2 / (6 * 10800 ^ 2) := by
    rw [div_div, mul_comm (10800 ^ 2 : ℝ) 6]; gcongr
  have : (s : ℝ) ^ 5 * (piLo : ℝ) ^ 4 / (120 * 10800 ^ 4) ≤
      (s : ℝ) ^ 5 * π ^ 4 / 10800 ^ 4 / 120 := by
    rw [div_div, mul_comm (10800 ^ 4 : ℝ) 120]; gcongr
  have : (s : ℝ) ^ 7 * π ^ 6 / 10800 ^ 6 / 5040 ≤
      (s : ℝ) ^ 7 * (piHi : ℝ) ^ 6 / (5040 * 10800 ^ 6) := by
    rw [div_div, mul_comm (10800 ^ 6 : ℝ) 5040]; gcongr
  linarith

/-! ### From rational brackets to the exact sine -/

theorem lt_of_hUpQ {q : ℚ} {K s : ℝ} (q0 : 0 ≤ (q : ℝ)) (q1 : (q : ℝ) ≤ 6000)
    (hq : (hUpQ q : ℝ) < K) (hs0 : 0 ≤ s) (hs : h s = K) : (q : ℝ) < s := by
  have hb := h_le q q0 q1
  by_contra hc; rw [not_lt] at hc
  rcases hc.lt_or_eq with hlt | heq
  · have := h_strictMono hs0 hlt q1; linarith
  · rw [heq] at hs; linarith

theorem le_of_hUpQ_le {q : ℚ} {K s : ℝ} (q0 : 0 ≤ (q : ℝ)) (q1 : (q : ℝ) ≤ 6000)
    (hq : (hUpQ q : ℝ) ≤ K) (hs0 : 0 ≤ s) (hs : h s = K) : (q : ℝ) ≤ s := by
  have hb := h_le q q0 q1
  by_contra hc; rw [not_le] at hc
  have := h_strictMono hs0 hc q1; linarith

theorem lt_of_hLowQ {q : ℚ} {K s : ℝ} (q0 : 0 ≤ (q : ℝ)) (q1 : (q : ℝ) ≤ 6000)
    (hq : K < (hLowQ q : ℝ)) (hs1 : s ≤ 6000) (hs : h s = K) : s < (q : ℝ) := by
  have hb := h_ge q q0 q1
  by_contra hc; rw [not_lt] at hc
  rcases hc.lt_or_eq with hlt | heq
  · have := h_strictMono q0 hlt hs1; linarith
  · rw [← heq] at hs; linarith

/-- A sine `mmm ss` as arcminutes. -/
def mins (v : ℕ) : ℚ := ((v / 100 : ℕ) : ℚ) + ((v % 100 : ℕ) : ℚ) / 60

/-- `k/60` in `ℚ`, cast to `ℝ`. -/
theorem kcast (k : ℕ) : (((k : ℚ) / 60 : ℚ) : ℝ) = (k : ℝ) / 60 := by push_cast; ring

/-- The 21 entries (0-based) that are exact to the second: all but `19, 20, 22`
(`k = 20, 21, 23`). -/
def goodIdx : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23]

/-- The exact-arithmetic comparisons for the 21 good entries: the arc half a second below
"sine + `k″`" exceeds its sine by less than `k″`, and the arc half a second above by more. -/
theorem nearest_checks : ∀ i ∈ goodIdx,
    0 < mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 - 1 / 120 ∧
      mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 < 6000 ∧
      hUpQ (mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 - 1 / 120) <
        ((i + 1 : ℕ) : ℚ) / 60 ∧
      ((i + 1 : ℕ) : ℚ) / 60 <
        hLowQ (mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120) := by
  decide +kernel

/-- **21 of the 24 are exact to the second.** For every `k` except `20, 21, 23`: if `s` is the arc
that exceeds its sine by exactly `k` seconds (it exists and is unique, `exists_arc`), its sine
`s − k″` is within half a second of the verse's value. (Entry `i` is `k = i + 1`.) -/
theorem table_nearest (i : ℕ) (hi : i ∈ goodIdx)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : h s = ((i + 1 : ℕ) : ℝ) / 60) :
    |(s - ((i + 1 : ℕ) : ℝ) / 60) - (mins (verseValues.getD i 0) : ℝ)| < 1 / 120 := by
  obtain ⟨c0, c1, c2, c3⟩ := nearest_checks i hi
  generalize ha : mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 - 1 / 120 = a at c0 c2
  generalize hb : mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 = b at c1 c3
  have a0 : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr c0
  have b1 : (b : ℝ) < 6000 := by exact_mod_cast c1
  have c2' : (hUpQ a : ℝ) < ((i + 1 : ℕ) : ℝ) / 60 := by rw [← kcast]; exact Rat.cast_lt.mpr c2
  have c3' : ((i + 1 : ℕ) : ℝ) / 60 < (hLowQ b : ℝ) := by rw [← kcast]; exact Rat.cast_lt.mpr c3
  have ea : (a : ℝ) = (mins (verseValues.getD i 0) : ℝ) + ((i + 1 : ℕ) : ℝ) / 60 - 1 / 120 := by
    rw [← ha]; push_cast; ring
  have eb : (b : ℝ) = (mins (verseValues.getD i 0) : ℝ) + ((i + 1 : ℕ) : ℝ) / 60 + 1 / 120 := by
    rw [← hb]; push_cast; ring
  have sa := lt_of_hUpQ a0.le (by linarith) c2' hs0 hs
  have sb := lt_of_hLowQ (by linarith) b1.le c3' hs1 hs
  rw [abs_lt]; constructor <;> linarith

/-- The comparisons for the three low entries (`k = 20, 21, 23`). -/
theorem low_checks : ∀ i ∈ [19, 20, 22],
    0 < mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 ∧
      mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 50 < 6000 ∧
      hUpQ (mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120) <
        ((i + 1 : ℕ) : ℚ) / 60 ∧
      ((i + 1 : ℕ) : ℚ) / 60 <
        hLowQ (mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 50) := by
  decide +kernel

/-- **The other three are low, but by less than 1.2″.** At `k = 20, 21, 23` the exact sine is
more than half a second above the verse's value, so the verse's value is not the nearest second,
and less than `1.2″` above it (numerically, by `1.10″`, `0.53″` and `0.57″`). -/
theorem table_low (i : ℕ) (hi : i ∈ [19, 20, 22])
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : h s = ((i + 1 : ℕ) : ℝ) / 60) :
    1 / 120 < (s - ((i + 1 : ℕ) : ℝ) / 60) - (mins (verseValues.getD i 0) : ℝ) ∧
      (s - ((i + 1 : ℕ) : ℝ) / 60) - (mins (verseValues.getD i 0) : ℝ) < 1 / 50 := by
  obtain ⟨c0, c1, c2, c3⟩ := low_checks i hi
  generalize hb : mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 = b at c0 c2
  generalize hc : mins (verseValues.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 50 = c at c1 c3
  have b0 : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr c0
  have c1' : (c : ℝ) < 6000 := by exact_mod_cast c1
  have c2' : (hUpQ b : ℝ) < ((i + 1 : ℕ) : ℝ) / 60 := by rw [← kcast]; exact Rat.cast_lt.mpr c2
  have c3' : ((i + 1 : ℕ) : ℝ) / 60 < (hLowQ c : ℝ) := by rw [← kcast]; exact Rat.cast_lt.mpr c3
  have eb : (b : ℝ) = (mins (verseValues.getD i 0) : ℝ) + ((i + 1 : ℕ) : ℝ) / 60 + 1 / 120 := by
    rw [← hb]; push_cast; ring
  have ec : (c : ℝ) = (mins (verseValues.getD i 0) : ℝ) + ((i + 1 : ℕ) : ℝ) / 60 + 1 / 50 := by
    rw [← hc]; push_cast; ring
  have sb := lt_of_hUpQ b0.le (by linarith) c2' hs0 hs
  have sc := lt_of_hLowQ (by linarith) c1'.le c3' hs1 hs
  constructor <;> linarith

/-- The comparisons for the printed values at `k = 7, 18`. -/
theorem printed_checks : ∀ i ∈ [6, 17],
    0 < mins (arcsinPrinted.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 ∧
      mins (arcsinPrinted.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 < 6000 ∧
      hUpQ (mins (arcsinPrinted.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120) <
        ((i + 1 : ℕ) : ℚ) / 60 := by
  decide +kernel

/-- **At `k = 7` and `18` the printed values are not the nearest second.** There the printed
values are more than half a second below the exact sine, while the verse's values are the nearest
second (`table_nearest`). At `k = 7` this is nearly a tie: the exact sine is within one third of
arc of the midpoint `202′08½″` (`entry7_tie`), so the verse's `09″` and the printed `08″` are
about `0.48″` and `0.52″` away, and the case for 9 rests on the letter (*dh*, `dh_positions`),
not on the arithmetic. At `k = 18` the verse is clearly the closer (about `0.34″` against
`0.66″`). At `k = 23` neither is the nearest; the printed value, one second below the verse's, is
then more than `1.5″` low (`table_low`). -/
theorem printed_low (i : ℕ) (hi : i ∈ [6, 17])
    {s : ℝ} (hs0 : 0 ≤ s) (hs : h s = ((i + 1 : ℕ) : ℝ) / 60) :
    1 / 120 < (s - ((i + 1 : ℕ) : ℝ) / 60) - (mins (arcsinPrinted.getD i 0) : ℝ) := by
  obtain ⟨c0, c1, c2⟩ := printed_checks i hi
  generalize hb : mins (arcsinPrinted.getD i 0) + ((i + 1 : ℕ) : ℚ) / 60 + 1 / 120 = b at c0 c1 c2
  have b0 : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr c0
  have b1 : (b : ℝ) < 6000 := by exact_mod_cast c1
  have c2' : (hUpQ b : ℝ) < ((i + 1 : ℕ) : ℝ) / 60 := by rw [← kcast]; exact Rat.cast_lt.mpr c2
  have eb : (b : ℝ) = (mins (arcsinPrinted.getD i 0) : ℝ) + ((i + 1 : ℕ) : ℝ) / 60 + 1 / 120 := by
    rw [← hb]; push_cast; ring
  have sb := lt_of_hUpQ b0.le b1.le c2' hs0 hs
  linarith

/-- **Entry 7 is nearly a tie.** At `k = 7` the exact sine exceeds the printed `202′08″` by more
than half a second plus half a third, and by less than half a second plus one third: it lies just
above the midpoint between the printed `08″` and the verse's `09″`. -/
theorem entry7_tie {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : h s = 7 / 60) :
    1 / 120 + 1 / 7200 < (s - 7 / 60) - (mins 20208 : ℝ) ∧
      (s - 7 / 60) - (mins 20208 : ℝ) < 1 / 120 + 1 / 3600 := by
  have c2 : hUpQ (mins 20208 + 7 / 60 + 1 / 120 + 1 / 7200) < 7 / 60 := by decide +kernel
  have c3 : 7 / 60 < hLowQ (mins 20208 + 7 / 60 + 1 / 120 + 1 / 3600) := by decide +kernel
  generalize hb : mins 20208 + 7 / 60 + 1 / 120 + 1 / 7200 = b at c2
  generalize hc : mins 20208 + 7 / 60 + 1 / 120 + 1 / 3600 = c at c3
  have hm : (mins 20208 : ℝ) = 202 + 8 / 60 := by simp only [mins]; push_cast; norm_num
  have eb : (b : ℝ) = (mins 20208 : ℝ) + 7 / 60 + 1 / 120 + 1 / 7200 := by
    rw [← hb]; push_cast; ring
  have ec : (c : ℝ) = (mins 20208 : ℝ) + 7 / 60 + 1 / 120 + 1 / 3600 := by
    rw [← hc]; push_cast; ring
  have c2' : (hUpQ b : ℝ) < 7 / 60 := by
    have := Rat.cast_lt (K := ℝ) |>.mpr c2
    push_cast at this; linarith
  have c3' : 7 / 60 < (hLowQ c : ℝ) := by
    have := Rat.cast_lt (K := ℝ) |>.mpr c3
    push_cast at this; linarith
  have sb := lt_of_hUpQ (by rw [eb, hm]; norm_num) (by rw [eb, hm]; norm_num) c2' hs0 hs
  have sc := lt_of_hLowQ (by rw [ec, hm]; norm_num) (by rw [ec, hm]; norm_num) c3' hs1 hs
  constructor <;> linarith

/-- The comparison behind `cubic_rule_off`. -/
theorem cubic_check :
    (mins 30436 + 1 / 120 + 1 / 3) ^ 3 < 24 * 10800 ^ 2 / (10 * piHi ^ 2) := by
  decide +kernel

/-- **The cube-root rule, read as giving the sine.** Krishnachandran (arXiv:2411.08296, eqs. 13
and 16) writes the rationale of the table as `s − m ≈ m³/(6R²)`, with the sine `m` cubed, so that
`m = (kR²/10)^{1/3}`. Read that way, at `k = 24` the cube root is more than `20″` above the exact
sine. But see `cubic_is_arc`: the same cube root is within `3″` of the exact *arc*, which is how
the rule works with the arc cubed (`s − m ≈ s³/(6R²)`), and how Ramasubramanian and Sriram (2011,
Table 2.2) and Krishnachandran's own check at `k = 24` in fact use it. -/
theorem cubic_rule_off {mc s : ℝ} (hmc : 0 ≤ mc) (hcube : mc ^ 3 = 24 * R ^ 2 / 10)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : h s = 24 / 60) : (s - 24 / 60) + 1 / 3 < mc := by
  have hn := table_nearest 23 (by decide) hs0 hs1 (by rw [hs]; norm_num)
  have hv : verseValues.getD 23 0 = 30436 := by decide
  rw [hv] at hn
  have hn' := (abs_lt.mp hn).2
  have hc := cubic_check
  have hm : (mins 30436 : ℝ) = 304 + 36 / 60 := by simp only [mins]; push_cast; norm_num
  have hc' : ((304 + 36 / 60 + 1 / 120 + 1 / 3 : ℝ)) ^ 3 <
      24 * 10800 ^ 2 / (10 * (piHi : ℝ) ^ 2) := by
    have := Rat.cast_lt (K := ℝ) |>.mpr hc
    simp only [mins] at this; push_cast at this; norm_num at this ⊢; linarith
  have hpi := pi_lt_piHi
  have hpi0 := Real.pi_pos
  have hH : (0 : ℝ) < piHi := by simp only [Yukti.Madhava.piHi]; norm_num
  have hR : 10800 / (piHi : ℝ) < R := by
    unfold R; exact div_lt_div_of_pos_left (by norm_num) hpi0 hpi
  have hR0 : (0 : ℝ) < 10800 / (piHi : ℝ) := by positivity
  have hR2 : (10800 / (piHi : ℝ)) ^ 2 < R ^ 2 := by nlinarith
  have e : 24 * 10800 ^ 2 / (10 * (piHi : ℝ) ^ 2) = 24 * (10800 / (piHi : ℝ)) ^ 2 / 10 := by
    field_simp
  rw [e] at hc'
  have hX3 : ((304 + 36 / 60 + 1 / 120 + 1 / 3 : ℝ)) ^ 3 < mc ^ 3 := by rw [hcube]; nlinarith
  have hXm : (304 + 36 / 60 + 1 / 120 + 1 / 3 : ℝ) < mc := by
    by_contra hcon; rw [not_lt] at hcon
    have := pow_le_pow_left₀ hmc hcon 3; linarith
  push_cast at hn'
  rw [hm] at hn'
  linarith

/-- **The cube root is the arc, to within 3″.** Under the same hypotheses as `cubic_rule_off`, the
cube root `(24R²/10)^{1/3}` lies between `s − 3″` and the exact arc `s` (it is `304′58.03″`; the arc
is `305′00.43″`). So with the arc cubed the rule gives the arc about `2.4″` short, and the sine, arc
minus `24″`, `2.4″` low; the verse's sine is within half a second (`table_nearest`). (Proof
contributed by a reviewer of this library.) -/
theorem cubic_is_arc {mc s : ℝ} (hmc : 0 ≤ mc) (hcube : mc ^ 3 = 24 * R ^ 2 / 10)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 6000) (hs : h s = 24 / 60) : s - 3 / 60 < mc ∧ mc < s := by
  have hn := table_nearest 23 (by decide) hs0 hs1 (by rw [hs]; norm_num)
  have hv : verseValues.getD 23 0 = 30436 := by decide
  rw [hv] at hn
  have hm : (mins 30436 : ℝ) = 304 + 36 / 60 := by simp only [mins]; push_cast; norm_num
  rw [hm] at hn
  obtain ⟨hn1, hn2⟩ := abs_lt.mp hn
  have hpi0 := Real.pi_pos
  have hpilo := Real.pi_gt_d6
  have hpihi := Real.pi_lt_d6
  have hR2 : R ^ 2 * π ^ 2 = 10800 ^ 2 := by unfold R; field_simp
  have hmp : mc ^ 3 * π ^ 2 = 279936000 := by
    rw [hcube]
    have : 24 * R ^ 2 / 10 * π ^ 2 = 24 * (R ^ 2 * π ^ 2) / 10 := by ring
    rw [this, hR2]; norm_num
  have p2lo : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpilo (by norm_num) (by norm_num)
  have p2hi : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ hpihi hpi0.le (by norm_num)
  have hmc3 : 0 ≤ mc ^ 3 := pow_nonneg hmc 3
  constructor
  · -- s - 3/60 < mc
    by_contra hcon; rw [not_lt] at hcon
    have hb : mc ≤ 305 + 1 / 120 - 3 / 60 := by linarith
    have h3 := pow_le_pow_left₀ hmc hb 3
    have : mc ^ 3 * π ^ 2 ≤ (305 + 1 / 120 - 3 / 60 : ℝ) ^ 3 * (3.141593 : ℝ) ^ 2 := by
      apply mul_le_mul h3 p2hi.le (by positivity) (by positivity)
    rw [hmp] at this
    norm_num at this
  · -- mc < s
    by_contra hcon; rw [not_lt] at hcon
    have ha : (305 - 1 / 120 : ℝ) ≤ mc := by linarith
    have h3 := pow_le_pow_left₀ (by norm_num) ha 3
    have : (305 - 1 / 120 : ℝ) ^ 3 * (3.141592 : ℝ) ^ 2 ≤ mc ^ 3 * π ^ 2 := by
      apply mul_le_mul h3 p2lo.le (by positivity) hmc3
    rw [hmp] at this
    norm_num at this

/-! ## 6. The Yuktibhāṣā's circumference, an example -/

/-- **Tampurān's example** (Krishnachandran, arXiv:2411.08296, §8.2 and Figure 4, which attribute
it to Rāmavarma (Maru) Tampurān). For a diameter of `1400′` the true circumference `1400π` is
`4398′13″47‴` to the nearest third. The worked computation, which starts from `22/7` (`4400′`)
and is carried out in sexagesimal, ends at `4398′14″24‴`, 37 thirds high. Where that comes from is
`tampuran_delta`. -/
theorem tampuran_example :
    round ((1400 * 3600 : ℝ) * π) = 15833627 ∧ 15833627 = 4398 * 3600 + 13 * 60 + 47 ∧
      4398 * 3600 + 14 * 60 + 24 = 15833627 + 37 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> norm_num <;> linarith

/-- **Where the 37 thirds come from**, in thirds of arc. In Krishnachandran's Figure 4 the
correction `Δ` is the difference of `700′13″17‴` and `699′46″43‴`, which is `26″34‴`, but the
figure writes `26″24‴`. The step from `Δ` to `δ = Δ + Δ³/(6D²)` adds less than a third. From
`4400′`, four times `26″24‴` gives the figure's `4398′14″24‴`; four times `26″34‴` would give
`4398′13″44‴`, 3 thirds low. (The figure's result also equals `1400 × 3.1416` exactly.) Whether
`26″24‴` is a slip in the computation or in its printing, we cannot say. -/
theorem tampuran_delta :
    (700 * 3600 + 13 * 60 + 17) - (699 * 3600 + 46 * 60 + 43) = 26 * 60 + 34 ∧
      1594 ^ 3 < 6 * (1400 * 3600) ^ 2 ∧
      4400 * 3600 - 4 * (26 * 60 + 24) = 4398 * 3600 + 14 * 60 + 24 ∧
      4400 * 3600 - 4 * (26 * 60 + 34) = 4398 * 3600 + 13 * 60 + 44 ∧
      ((4398 * 3600 + 14 * 60 + 24 : ℕ) : ℚ) = 1400 * 3600 * (31416 / 10000) := by
  norm_num

/-! ## 7. The small-arc rule, run backwards -/

/-- **The arc of a small sine** (*Tantrasaṅgraha* 2.37, as Śaṅkara Vāriyar explains it;
Krishnachandran §4.2): `arc ≈ jyā + jyā³/(6R²)`. On the unit circle, for `0 ≤ x ≤ ½`, `arcsin x`
is `x + x³/6` within `x⁵/9`. This is the rule applied once, the first step of Vāriyar's iteration
(section 3), which repeats it. -/
theorem inverse_small_arc {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |arcsin x - (x + x ^ 3 / 6)| ≤ x ^ 5 / 9 := by
  set θ := arcsin x with hθdef
  have hsin : sin θ = x := Real.sin_arcsin (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hx0
  have hθpi : θ ≤ π / 2 := Real.arcsin_le_pi_div_two x
  have hθ54 : θ ≤ 54 / 100 := by
    by_contra hc; rw [not_le] at hc
    have h1 : sin (54 / 100) < sin θ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hθpi hc
    have h2 : (54 / 100 : ℝ) - (54 / 100) ^ 3 / 6 < sin (54 / 100) :=
      Real.sin_gt_sub_cube (by norm_num)
    norm_num at h2; linarith
  have hle : x ≤ θ := by rw [← hsin]; exact Real.sin_le hθ0
  have hlow : θ - θ ^ 3 / 6 ≤ x := by
    rcases hθ0.lt_or_eq with hpos | hzero
    · rw [← hsin]; exact (Real.sin_gt_sub_cube hpos).le
    · rw [← hzero]; simp; linarith
  have hup : x ≤ θ - θ ^ 3 / 6 + θ ^ 5 / 120 := by
    rw [← hsin]; exact sin_le_three hθ0 (by linarith)
  have hθ2 : θ ^ 2 ≤ 3 / 10 := by nlinarith
  have hθx : θ ≤ 100 / 95 * x := by nlinarith
  have hx3 : x ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ hx0 hle 3
  have hθ5 : θ ^ 5 ≤ (100 / 95 * x) ^ 5 := pow_le_pow_left₀ hθ0 hθx 5
  have hd : θ - x ≤ θ ^ 3 / 6 := by linarith
  have hd0 : 0 ≤ θ - x := by linarith
  -- θ³ − x³ = (θ − x)(θ² + θx + x²) ≤ (θ − x)·3θ²
  have hcube : θ ^ 3 - x ^ 3 ≤ (θ - x) * (3 * θ ^ 2) := by
    have : θ ^ 3 - x ^ 3 = (θ - x) * (θ ^ 2 + θ * x + x ^ 2) := by ring
    rw [this]; apply mul_le_mul_of_nonneg_left _ hd0; nlinarith
  have hupper : θ - (x + x ^ 3 / 6) ≤ θ ^ 5 / 12 := by
    have : (θ - x) * (3 * θ ^ 2) ≤ θ ^ 3 / 6 * (3 * θ ^ 2) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    nlinarith
  have hlower : -(θ ^ 5 / 120) ≤ θ - (x + x ^ 3 / 6) := by nlinarith
  have hc5 : (100 / 95 * x) ^ 5 = (100 / 95) ^ 5 * x ^ 5 := by ring
  have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  rw [abs_le]; constructor <;> nlinarith

end Yukti.Arcsin
