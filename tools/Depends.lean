import Yukti
/-!
What the two reconstructed proofs depend on. Run by `tools/audit.sh`; prints JSON.

The README and the website say that the proofs of Mādhava's series for π and for the sine follow
the *Yuktibhāṣā* and do not use Mathlib's own proofs of those series. This file checks that claim
instead of asserting it: for each proof it walks every declaration the proof depends on, through
types and proof terms, and fails if any of Mathlib's series theorems (or any integral) is among
them. It also lists the facts about sine, cosine and arcs that the proofs do take directly from
Mathlib, so the website can show them: Mathlib proves several of those with calculus, where
Jyeṣṭhadeva argues from similar triangles.

Mathlib defines sine and cosine through the exponential series, so that definition lies under
every statement about them; what is checked here is that no *theorem* expanding sine, cosine or
arctangent in a series is used.
-/
open Lean

/-- Every constant reachable from `root` through types and values. -/
def depClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      for u in used do
        unless seen.contains u do todo := todo.push u
  return seen

/-- Constants outside the `Yukti` namespace used in one step by the `Yukti` declarations of a
closure: what the proof takes from Mathlib directly. -/
def directUses (env : Environment) (c : NameSet) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in c.toList do
    unless (`Yukti).isPrefixOf n do continue
    if let some ci := env.find? n then
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      for u in used do
        unless (`Yukti).isPrefixOf u do out := out.insert u
  return out

/-- Mathlib's own statements of the series, their Taylor bounds, and integration. -/
def seriesTheorems : List Name :=
  [`Real.tendsto_sum_pi_div_four, `Real.hasSum_arctan,
   `Real.hasSum_sin, `Real.hasSum_cos, `Complex.hasSum_sin, `Complex.hasSum_cos,
   `intervalIntegral, `MeasureTheory.integral]

/-- Taylor estimates of sine and cosine, which the sine proof must also avoid. -/
def taylorBounds : List Name :=
  [`Real.sin_bound, `Real.cos_bound, `Complex.sin_bound, `Complex.cos_bound]

def mentions (s : String) (subs : List String) : Bool := subs.any fun sub => (s.splitOn sub).length > 1

/-- The directly used facts worth showing: trigonometry, arcs, derivatives, factorial limits. -/
def shown (n : Name) : Bool :=
  let s := n.toString
  (s.startsWith "Real." && mentions s ["sin", "cos", "tan", "pi", "factorial"]) ||
    mentions s ["deriv", "Deriv"]

open Elab Command in
elab "#depends" : command => do
  let env ← getEnv
  let targets : List (String × Name × List Name) :=
    [("pi", `Yukti.Yuktibhasa.madhava_leibniz_jyesthadeva, seriesTheorems),
     ("sine", `Yukti.Yuktibhasa.madhava_sine_yuktibhasa, seriesTheorems ++ taylorBounds)]
  let mut fields : Array (String × Json) := #[]
  for (key, root, forbidden) in targets do
    unless env.contains root do throwError "{root} is not a theorem of the library"
    for f in forbidden do
      -- a renamed Mathlib theorem must not make the check pass by accident
      unless env.contains f do throwError "{f} is not in Mathlib any more: update tools/Depends.lean"
    let c := depClosure env root
    for f in forbidden do
      if c.contains f then throwError "{root} depends on {f}"
    let direct := (directUses env c).toList.filter shown |>.map (·.toString)
    fields := fields.push (key, Json.mkObj [
      ("theorem", Json.str root.toString),
      ("dependencies", Json.num c.toList.length),
      ("ownDeclarations", Json.num (c.toList.filter ((`Yukti).isPrefixOf ·)).length),
      ("absent", Json.arr (forbidden.toArray.map fun f => Json.str f.toString)),
      ("takenFromMathlib", Json.arr ((direct.toArray.qsort (· < ·)).map Json.str))])
  IO.println (Json.mkObj fields.toList).compress

#depends
