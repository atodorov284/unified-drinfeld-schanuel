#!/usr/bin/env bash
# Quick local stand-in for `lake comparator` (which needs Linux with bwrap).
#
# For every project constant reachable from the theorems in comparator.json, it
# compares kind, universe parameters, type and (except for those theorems) value
# between the Challenge and Solution environments, as Comparator does. It does not
# replace Comparator: it does not re-check proofs in a sandbox or check axioms
# (for those, see scripts/PrintAxioms.lean and the "Palomar checks" workflow).
#
# Usage: scripts/check-challenge.sh   (after `lake build Challenge Solution`)
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sides=()
targets=$(python3 -c 'import json; print(" ".join("`"+n for n in json.load(open("comparator.json"))["theorem_names"]))')
for side in $(python3 -c 'import json; c=json.load(open("comparator.json")); print(c["challenge_module"], c["solution_module"])'); do
  cat > "$tmp/Dump.lean" <<EOF
import $side
open Lean
run_cmd do
  let env ← getEnv
  let trusted := [\`Mathlib, \`Init, \`Lean, \`Std, \`Batteries, \`Aesop, \`Qq, \`Plausible, \`ImportGraph, \`LeanSearchClient, \`ProofWidgets]
  let isOurs (n : Name) : Bool := match env.getModuleIdxFor? n with
    | none => true
    | some i => !(trusted.contains (env.header.moduleNames[i.toNat]!).getRoot)
  let targets : List Name := [$(echo $targets | sed 's/ /, /g')]
  let mut todo := targets
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n || !isOurs n then continue
    seen := seen.insert n
    let some ci := env.find? n | out := out.push s!"{n} MISSING"; continue
    let v := if targets.contains n then none else ci.value? (allowOpaque := true)
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | _ => "other"
    out := out.push s!"{n} {kind} {ci.levelParams} type:{hash ci.type} value:{v.map hash}"
    todo := todo ++ ci.type.getUsedConstants.toList ++ ((v.map (·.getUsedConstants.toList)).getD [])
    if let .inductInfo i := ci then todo := todo ++ i.ctors
  for l in out.qsort (· < ·) do IO.println l
EOF
  lake env lean "$tmp/Dump.lean" > "$tmp/$side.txt"
  sides+=("$side")
done
if diff "$tmp/${sides[0]}.txt" "$tmp/${sides[1]}.txt"; then
  echo "OK: $(wc -l < "$tmp/${sides[0]}.txt" | tr -d ' ') constants match between ${sides[0]} and ${sides[1]}."
else
  echo "MISMATCH: lines marked < are ${sides[0]}, > are ${sides[1]}." >&2
  exit 1
fi
