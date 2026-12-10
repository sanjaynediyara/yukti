import Yukti
/-!
Print every documented theorem of the `Yukti` namespace as JSON (name, module, line, docstring,
statement as Lean pretty-prints it). Used by the website: `tools/export_site_data.py` runs it.
-/
open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut rows : Array (String × Nat × Json) := #[]
  for (name, ci) in env.constants.toList do
    unless (`Yukti).isPrefixOf name do continue
    unless ci matches .thmInfo _ do continue
    if name.isInternal then continue
    let some doc ← findDocString? env name | continue
    let mod := match env.getModuleIdxFor? name with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `unknown
    let line ← liftCoreM do
      match ← findDeclarationRanges? name with
      | some r => pure r.range.pos.line
      | none => pure 0
    let ty ← liftTermElabM do
      withOptions (fun o => o.set `format.width (90 : Nat)) do
        pure (toString (← ppExpr ci.type))
    rows := rows.push (toString mod, line, Json.mkObj [("name", toString name),
      ("module", toString mod), ("line", line), ("doc", doc.trimAscii.toString), ("type", ty)])
  let sorted := rows.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1))
  IO.println (Json.arr (sorted.map (·.2.2))).compress
