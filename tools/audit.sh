#!/bin/sh
# Audit: no sorry/admit/native_decide/axiom in the sources, and every theorem depends only on
# Lean's three standard axioms (propext, Classical.choice, Quot.sound).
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
lake env lean "$tmp"
