#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

kayo=${1:-kayo}
mkdir -p .lake
root=$(mktemp -d .lake/reference.XXXXXXXX)
trap 'rm -rf -- "$root"' EXIT
corpus=../../semantics/kayo-lang/corpus
sed -n '/^const LEDGER: /,/^";/p' ../../crates/kayo-dsl/tests/integration/certify_bridge.rs |
  sed '1d;$d' > "$root/Utxo.kayo"

certify_machine() {
  "$kayo" lean certify "$2" --machine "$1" --out "$root/$1"
}

certify_machine Sm83Coroutine "$corpus/38-machine-states-typestate.kayo"
certify_machine TokenBank "$corpus/17-law-steps-invariant-term.kayo"
certify_machine DisjointStepper "$corpus/47-z3-disjoint-guards-and-law.kayo"
certify_machine Guarded "$corpus/13-atomic-where-rollback.kayo"
certify_machine Utxo "$root/Utxo.kayo"

extract_enums() {
  local spec=$1 type
  shift
  for type in "$@"; do
    sed -sn "/^inductive $type where/,/^[^ ]/{
      /^inductive $type where/p
      /^  |/p
    }" "$spec/"*Decls.lean
  done
  for type in "$@"; do
    sed -sn "/^def __kayo_tag_$type :/,/^instance : KayoKeyOrd $type :/p" "$spec/"*Cmp.lean
  done
  for type in "$@"; do
    sed -sn "/^def __kayo_canon_$type (/,/^instance : Repr $type where/p" "$spec/"*Canon.lean
  done
}

extract_reference() {
  local m spec
  printf 'import KayoBridge.RuleOutcome\nimport KayoBridge.Encode\n\n'
  sed -n '/^set_option autoImplicit /p; /^set_option linter.unusedVariables /p' "$root/TokenBank/Spec/Spec/Types.lean"
  printf '\nopen KayoSpec\nnamespace KayoBridge.Reference\n\nopen RuleOutcome\n\n'
  sed -n '/^structure __KayoHooks/,/^def __KayoHooks.empty/p' "$root/TokenBank/Spec/Spec/Types.lean"
  for m in Sm83Coroutine TokenBank DisjointStepper Guarded Utxo; do
    echo
    spec=$root/$m/Spec/Spec
    case "$m" in
      Sm83Coroutine) extract_enums "$spec" Reg Op ;;
      Guarded) extract_enums "$spec" Ev ;;
    esac
    sed -sn "/^structure ${m}Tapes/,/^structure ${m}StepRec/{
      /^structure ${m}StepRec/!p
    }" "$spec/"*.lean
    sed -sn "/^def ${m}_rule_/,/^end$/p" "$spec/"*.lean
    echo
    sed -n "/^namespace Bridge\./,/^instance : ToKore ${m}StepRec/{
      /^namespace Bridge\./d
      /^instance : ToKore ${m}StepRec/d
      p
    }" "$root/$m/Bridge/$m.lean" | sed -E 's/^instance encode[^ ]+ :/instance :/'
  done
  echo 'end KayoBridge.Reference'
}

extract_reference > "$root/Reference.lean"
if [[ ${2:-} == --refresh ]]; then
  lake build KayoBridge +KayoBridge.RuleOutcome
  lake env lean "$root/Reference.lean"
  cp "$root/Reference.lean" examples/Reference.lean
else
  diff -u examples/Reference.lean "$root/Reference.lean"
fi
lake build KayoBridge KayoBridgeCertificates KayoBridgeExamples KoreLean.Parser
for m in Sm83Coroutine TokenBank DisjointStepper Guarded Utxo; do
  (cd "$root/$m" && lake build && lake env lean --run tools/AuditBridge.lean)
done
