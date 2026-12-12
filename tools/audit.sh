#!/bin/sh
# Audit: no sorry/admit/native_decide/axiom in the sources, and nothing that adds a declaration
# around the kernel; every file under Yukti/ is part of the library that `lake build` checks; every
# theorem depends only on Lean's three standard axioms (propext, Classical.choice, Quot.sound); the
# two reconstructed proofs (the series for pi and for the sine) do not depend on Mathlib's own
# proofs of those series (tools/Depends.lean); and every module, replayed declaration by
# declaration through Lean's kernel by `leanchecker` (which ships with the toolchain), is accepted.
# Writes the counts to website/src/data/{audit,depends}.json. Run after `lake build`.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
echo "== forbidden words in Yukti/"
if grep -rnE '\bsorry\b|\badmit\b|native_decide|^axiom |^\s*axiom |maxHeartbeats 0|implemented_by|@\[extern|skipKernelTC|addDecl|modifyEnv' Yukti Yukti.lean; then
  echo "FAIL: forbidden construct found"; exit 1
fi
echo "none"
echo "== every file under Yukti/ is imported, directly or not, by Yukti.lean"
# `lake build` checks only what Yukti.lean imports; a file left out would be counted on the site
# but never checked.
python3 - <<'PYTHON'
import pathlib, re, sys
files = {".".join(p.with_suffix("").parts) for p in pathlib.Path("Yukti").rglob("*.lean")}
seen, todo = set(), ["Yukti"]
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    src = pathlib.Path(*m.split(".")).with_suffix(".lean").read_text()
    todo += [i for i in re.findall(r"^import\s+(\S+)", src, re.M) if i in files]
left = sorted(files - seen)
if left:
    print("not imported:", *left, sep="\n  ")
    print("FAIL: import them in Yukti.lean")
    sys.exit(1)
print(len(files), "files, all imported")
PYTHON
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
echo "== kernel replay: every module's declarations checked again by Lean's kernel (leanchecker)"
# The axiom check above trusts the environment Lean built. A metaprogram can add a declaration
# without the kernel checking it (for instance under debug.skipKernelTC), and such a declaration
# reports no axioms. leanchecker adds every declaration of a module, read back from its .olean,
# through the kernel again, so it rejects one. One module at a time keeps memory low.
mods="Yukti $(find Yukti -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)"
k=0
for m in $mods; do
  out=$(LEAN_NUM_THREADS=2 lake env leanchecker "$m" 2>&1) || { echo "$out"; echo "FAIL: kernel replay of $m"; exit 1; }
  k=$((k + 1))
done
echo "$k modules replayed, all accepted"
