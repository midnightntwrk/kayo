#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}

timed() {
    local metric=$1 start
    shift
    start=$(date +%s%N)
    "$@" >&2
    echo "${metric}_ms = $(( ($(date +%s%N) - start) / 1000000 ))"
}

profile() (
    set -o pipefail
    local file=$1 setup
    setup=$(mktemp) || return
    trap 'rm -f "$setup"' EXIT
    lake setup-file "$file" > "$setup" || return
    awk -v ns="$2" '
      # Place the wrapper before any documentation and attributes on the declaration.
      NR == FNR {
        if (/^module([[:space:]]|$)/) moduleMode = 1
        if (/^(module|prelude)([[:space:]]|$)|^((public|meta)[[:space:]]+)*import[[:space:]]+/) last = FNR
        if (/^[[:space:]]*\/--/) { prefix = FNR; doc = 1 }
        if (doc) { if (/-\//) doc = 0; next }
        if (/^[[:space:]]*mutual([[:space:]]|--|\/-|$)/) { mutual = 1; prefix = 0; next }
        if (mutual) {
          if (/^[[:space:]]*end[[:space:]]*((--|\/-).*)?$/) { mutual = 0; prefix = 0 }
          next
        }
        if (/^[[:space:]]*@\[[^]]*\][[:space:]]*$/) {
          if (!prefix) prefix = FNR
          next
        }
        if (match($0, /^[[:space:]]*(@\[[^]]*\][[:space:]]+|(public|private|protected)[[:space:]]+)*theorem[[:space:]]+/)) {
          decl = substr($0, RLENGTH + 1)
          if (match(decl, /^(«[^»]*»|[^[:space:]:({«»]+)+/))
            bench[prefix ? prefix : FNR] = substr(decl, 1, RLENGTH)
        }
        if (NF) prefix = 0
        next
      }
      FNR == last + 1 {
        print (moduleMode ? "public meta " : "") "import Lean.Elab.Command"
        print "set_option Elab.async false"
        print "open Lean Elab Command in"
        print "elab \"#bench \" name:ident cmd:command : command => do"
        print "  let start ← IO.getNumHeartbeats"
        print "  elabCommand cmd"
        print "  let cost := (← IO.getNumHeartbeats) - start"
        print "  let root := ((← getCurrNamespace) ++ name.getId).replacePrefix `" ns " Name.anonymous"
        print "  let label := root.toString"
        print "  let key := if label.toList.all (fun c => c.isAlphanum || \"_-\".contains c) then label else reprStr label"
        print "  IO.println s!\"{key} = {cost}\""
      }
      FNR in bench { print "#bench " bench[FNR] }
      {print}
    ' "$file" "$file" | lake env lean --setup "$setup" --stdin |
        awk '/^([A-Za-z0-9_-]+|"([^"\\]|\\.)*") = [0-9]+$/ { print; next } { print > "/dev/stderr" }'
)

report() {
    local namespace=$1 file files=()
    for file in "$namespace.lean" "$namespace"/*.lean; do
        if [[ -f $file ]]; then files+=("$file"); fi
    done
    if (( ${#files[@]} == 0 )); then
        echo "No Lean proof files found for $namespace" >&2
        return 1
    fi
    "$kayo" lean audit . >&2 || return
    mkdir -p .lake || return
    for file in "${files[@]}"; do profile "$file" "$namespace" || return; done > .lake/counts
    awk 'END {print "proof_loc = " NR}' "${files[@]}"
    awk '{sum += $NF; n++} END {print "theorems = " n+0; print "heartbeats = " sum+0}' .lake/counts
    echo '[current.raw_heartbeats]'
    cat .lake/counts
}
