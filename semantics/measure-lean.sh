#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}

timed() {
    local metric=$1 start
    shift
    start=$(date +%s%N)
    "$@" >&2
    echo "${metric}_ms = $(( ($(date +%s%N) - start) / 1000000 ))"
}

profile() {
    local file=$1
    awk -v ns="$2" '
      /^open KayoSpec$/ {
        print "set_option Elab.async false"
        print "open Lean Elab Command in"
        print "elab \"#bench \" name:ident cmd:command : command => do"
        print "  let start ← IO.getNumHeartbeats"
        print "  elabCommand cmd"
        print "  let cost := (← IO.getNumHeartbeats) - start"
        print "  let root := ((← getCurrNamespace) ++ name.getId).replacePrefix `" ns " Name.anonymous"
        print "  let key := if root.isAtomic then root.toString else reprStr root.toString"
        print "  IO.println s!\"{key} = {cost}\""
      }
      /^theorem / {print "#bench " $2}
      {print}
    ' "$file" | lake env lean --stdin
}

report() {
    local namespace=$1 file
    "$kayo" lean audit . >&2
    "$kayo" lean freeze-check . --freeze freeze.txt >&2
    awk '/^theorem / {n++} END {print "proof_loc = " NR; print "theorems = " n}' "$namespace"/*.lean
    for file in "$namespace"/*.lean; do profile "$file" "$namespace"; done > .lake/counts
    awk '{sum += $3} END {print "heartbeats = " sum}' .lake/counts
    echo '[current.raw_heartbeats]'
    cat .lake/counts
}
