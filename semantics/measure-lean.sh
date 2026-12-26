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
    # Resolve this package's modules before stale names in dependency build trees.
    awk -v ns="$2" '
      # Place the wrapper before any documentation and attributes on the declaration.
      NR == FNR {
        if (/^(public )?import /) last = FNR
        if (/^[[:space:]]*\/--/) { prefix = FNR; doc = 1 }
        if (doc) { if (/-\//) doc = 0; next }
        if (/^[[:space:]]*@\[[^]]*\][[:space:]]*$/) {
          if (!prefix) prefix = FNR
          next
        }
        if (/^[[:space:]]*(@\[[^]]*\][[:space:]]+|public[[:space:]]+|private[[:space:]]+|protected[[:space:]]+)*theorem[[:space:]]+/) {
          decl = $0
          sub(/^.*theorem[[:space:]]+/, "", decl)
          sub(/[[:space:]:({].*$/, "", decl)
          bench[prefix ? prefix : FNR] = decl
        }
        if (NF) prefix = 0
        next
      }
      FNR == last + 1 {
        print "import Lean.Elab.Command"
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
      FNR in bench { print "#bench " bench[FNR] }
      {print}
    ' "$file" "$file" | lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" lean --stdin'
}

report() {
    local namespace=$1 file
    "$kayo" lean audit . >&2
    awk 'END {print "proof_loc = " NR}' "$namespace"/*.lean
    for file in "$namespace"/*.lean; do profile "$file" "$namespace"; done > .lake/counts
    awk '$2 == "=" {sum += $3; n++} END {print "theorems = " n+0; print "heartbeats = " sum+0}' .lake/counts
    echo '[current.raw_heartbeats]'
    cat .lake/counts
}
