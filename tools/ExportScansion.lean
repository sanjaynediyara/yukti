import Yukti
/-!
Print the scansion (syllable weights, as a string of `L` and `G`) of every verse the website
shows, as JSON, so the site's metre marks come from Lean. Used by `tools/export_site_data.py`.
-/
open Lean Yukti Yukti.Verses

def wstr (ws : List Prosody.W) : String :=
  String.join (ws.map fun w => match w with | .L => "L" | .G => "G")

def scanOf (s : String) : Json :=
  match Prosody.scan s with
  | some sc => Json.str (wstr sc.weights)
  | none => Json.null

def formName : Option Chandas.AnuForm → String
  | some .pathya => "pathyā" | some .na => "na-vipulā" | some .bha => "bha-vipulā"
  | some .ma => "ma-vipulā" | some .ra => "ra-vipulā" | none => "does not scan"

#eval IO.println <| Json.compress <| Json.mkObj [
  ("sine", Json.arr ((sineRowsIAST.zip Chandas.sineForms).toArray.map fun (s, f) =>
      Json.mkObj [("scan", scanOf s), ("form", Json.str (formName f))])),
  ("verse7", Json.arr (sineVerse7Padas.toArray.map scanOf)),
  ("pi", Json.arr (madhavaPiVerse.toArray.map scanOf)),
  ("ts214", Json.arr (ts214Padas.toArray.map scanOf)),
  ("ts217", Json.arr (ts217Padas.toArray.map scanOf)),
  ("vidvan", scanOf vidvanPada),
  ("stena", scanOf stenaPada),
  ("arcsin", Json.arr (arcsinVerse.toArray.map fun l => Json.mkObj [("scan", scanOf l),
      ("morae", match Prosody.scan l with
        | some sc => Json.num (Prosody.morae sc.weights) | none => Json.null)]))]
