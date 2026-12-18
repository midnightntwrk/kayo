#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

kayo=${1:-kayo}
mkdir -p .lake
root=$(mktemp -d .lake/reference.XXXXXXXX)
trap 'rm -rf -- "$root"' EXIT
corpus=../../semantics/kayo-lang/corpus
sed -n '/^const LEDGER: /,/^";/p' ../../crates/kayo-dsl/tests/certify_bridge.rs |
  sed '1d;$d' > "$root/Utxo.kayo"

certify_machine() {
  "$kayo" certify "$2" --machine "$1" --out "$root/$1"
}

certify_machine Sm83Coroutine "$corpus/38-machine-states-typestate.kayo"
certify_machine TokenBank "$corpus/17-law-steps-invariant-term.kayo"
certify_machine DisjointStepper "$corpus/47-z3-disjoint-guards-and-law.kayo"
certify_machine Guarded "$corpus/13-atomic-where-rollback.kayo"
certify_machine Utxo "$root/Utxo.kayo"

extract_reference() {
  printf 'import KayoBridge.Encode\n\n'
  sed -n '/^set_option autoImplicit /p; /^set_option linter.unusedVariables /p' "$root/TokenBank/Spec/Spec/Types.lean"
  printf '\nopen KayoSpec\nnamespace KayoBridge.Reference\n\n'
  sed -n '/^inductive KayoRule/,/^def __KayoHooks.empty/p' "$root/TokenBank/Spec/Spec/Types.lean"
  for m in Sm83Coroutine TokenBank DisjointStepper Guarded Utxo; do
    echo
    sed -n '/^inductive Reg where\|^inductive Ev where/,/^inductive KayoRule/{
      /^inductive KayoRule/!p
    }' "$root/$m/Spec/Spec/Types.lean"
    sed -n "/^structure ${m}Tapes/,/^end$/{
      /^structure ${m}StepRec/,/^def ${m}_rule_/{ /^def ${m}_rule_/!d; }
      p
    }" "$root/$m/Spec/Spec/"*.lean
    echo
    sed -n "/^namespace Bridge\./,/^instance : ToKore ${m}StepRec/{
      /^namespace Bridge\./d
      /^instance : ToKore ${m}StepRec/d
      p
    }" "$root/$m/Bridge/$m.lean"
  done
  echo 'end KayoBridge.Reference'
}

lake build KayoBridge KoreLean.Parser
extract_reference > "$root/Reference.lean"
diff -u KayoBridge/Reference.lean "$root/Reference.lean"
lake env lean --run tools/CheckEmission.lean "$root"
