#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
kayo=${KAYO:-../../target/debug/kayo}

timed() {
    local metric=$1 start
    shift
    start=$(date +%s%N)
    "$@" >&2
    echo "${metric}_ms = $(( ($(date +%s%N) - start) / 1000000 ))"
}

profile() {
    local file=$1
    awk '
      /^open KayoSpec$/ {
        print "set_option Elab.async false"
        print "open Lean Elab Command in"
        print "elab \"#bench \" name:ident cmd:command : command => do"
        print "  let start ← IO.getNumHeartbeats"
        print "  elabCommand cmd"
        print "  let cost := (← IO.getNumHeartbeats) - start"
        print "  let root := ((← getCurrNamespace) ++ name.getId).replacePrefix `KayoLangProofs Name.anonymous"
        print "  let key := if root.isAtomic then root.toString else reprStr root.toString"
        print "  IO.println s!\"{key} = {cost}\""
      }
      /^theorem / {print "#bench " $2}
      {print}
    ' "$file" | lake env lean --stdin
}

./generate.sh >&2
lake clean >&2
timed cold lake build
proof=KayoLangProofs/Arithmetic.lean
cp "$proof" .lake/Arithmetic.orig
trap 'cp .lake/Arithmetic.orig "$proof"; ./generate.sh >&2' EXIT
sed -i '/^theorem checked_div_zero /,/^$/s/:= by$/:= by\n  show _ = _/' "$proof"
! cmp -s .lake/Arithmetic.orig "$proof" || exit 1
timed warm lake build
cp .lake/Arithmetic.orig "$proof"
lake build >&2
mkdir -p .lake/leaf
cp ../../semantics/kayo-lang/spec/*.kayo .lake/leaf/
sed -i '/^pub fn parse_kayo_ok/,/^}/s/Option::None => false/Option::None => !true/' .lake/leaf/main.kayo
! cmp -s .lake/leaf/main.kayo ../../semantics/kayo-lang/spec/main.kayo || exit 1
timed leaf_emit ./generate.sh .lake/leaf/main.kayo
timed leaf_build lake build
./generate.sh >&2
trap - EXIT
lake build >&2
timed regenerate ./generate.sh
timed unchanged lake build
"$kayo" lean audit . >&2
"$kayo" lean freeze-check . --freeze freeze.txt >&2
echo "proof_loc = $(cat KayoLangProofs/*.lean | wc -l)"
echo "theorems = $(grep -h '^theorem ' KayoLangProofs/*.lean | wc -l)"
for file in KayoLangProofs/*.lean; do profile "$file"; done > .lake/counts
awk '{sum += $3} END {print "heartbeats = " sum}' .lake/counts
echo '[iteration.raw_heartbeats]'
cat .lake/counts
