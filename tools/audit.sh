#!/bin/sh
# Audit: no sorry/admit/native_decide/axiom in the sources; every theorem depends only on Lean's
# three standard axioms (propext, Classical.choice, Quot.sound); and the two reconstructed proofs
# (the series for pi and for the sine) do not depend on Mathlib's own proofs of those series
# (tools/Depends.lean). Writes the counts to website/src/data/{audit,depends}.json.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
echo "== forbidden words in Yukti/"
if grep -rnE '\bsorry\b|\badmit\b|native_decide|^axiom |^\s*axiom |maxHeartbeats 0|implemented_by|@\[extern' Yukti Yukti.lean; then
  echo "FAIL: forbidden construct found"; exit 1
fi
echo "none"
echo "== axioms of every theorem in the Yukti namespace"
tmp=$(mktemp -d)/AuditAxioms.lean
cat > "$tmp" <<'LEAN'
import Yukti
open Lean Elab Command in
elab "#audit_yukti" : command => do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad := 0
  for (name, ci) in env.constants.toList do
    unless (`Yukti).isPrefixOf name do continue
    unless ci matches .thmInfo _ do continue
    if name.isInternal then continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms name
    for a in axs do
      unless ok.contains a do
        bad := bad + 1
        logError m!"{name} depends on {a}"
  logInfo m!"{n} theorems checked, {bad} use a non-standard axiom"
#audit_yukti
LEAN
out=$(lake env lean "$tmp") || { echo "$out"; echo "FAIL: axiom audit"; exit 1; }
echo "$out"
n=$(echo "$out" | grep -o '[0-9][0-9]* theorems checked, 0 use' | cut -d' ' -f1)
[ -n "$n" ] || { echo "FAIL: could not read the audit count"; exit 1; }
printf '{\n "theoremsChecked": %s\n}\n' "$n" > website/src/data/audit.json
echo "== what the reconstructed proofs depend on"
dep=$(lake env lean tools/Depends.lean) || { echo "$dep"; echo "FAIL: dependency check"; exit 1; }
echo "$dep" | tail -1 | python3 -c "import json,sys; d=json.load(sys.stdin); json.dump(d, open('website/src/data/depends.json','w'), indent=1); [print(k+':', v['dependencies'], 'dependencies, none of Mathlib\'s series theorems among them') for k,v in d.items()]"
