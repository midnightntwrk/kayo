#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}

timed() {
    local metric=$1 start
    shift
    start=$(date +%s%N)
    "$@" >&2 || return
    echo "${metric}_ms = $(( ($(date +%s%N) - start) / 1000000 ))"
}

profile() (
    set -o pipefail
    local file=$1 setup last
    setup=$(mktemp) || return
    trap 'rm -f "$setup"' EXIT
    lake setup-file "$file" > "$setup" || return
    last=$(awk '/^(module|prelude)([[:space:]]|$)|^((public|meta)[[:space:]]+)*import[[:space:]]+/ { last = NR }
                END { print last+0 }' "$file") || return
    {
        head -n "$last" "$file"
        if grep -Eq '^module([[:space:]]|$)' "$file"; then printf 'public meta '; fi
        cat <<EOF
import Lean.Elab.Declaration
set_option Elab.async false
open Lean Elab Command in
@[command_elab Lean.Parser.Command.declaration, command_elab Lean.Parser.Command.mutual]
public meta def kayoBench : CommandElab := fun cmd => do
  let group := cmd.isOfKind \`\`Parser.Command.mutual
  let decls := if group then cmd[1].getArgs else #[cmd]
  let mut names := #[]
  for decl in decls do
    if decl[1].isOfKind \`\`Parser.Command.theorem then
      let root := ((← getCurrNamespace) ++ decl[1][1][0].getId).replacePrefix \`$2 Name.anonymous
      names := names.push root.toString
  if names.isEmpty then throwUnsupportedSyntax
  let start ← IO.getNumHeartbeats
  if group then elabMutual cmd else elabDeclaration cmd
  let cost := (← IO.getNumHeartbeats) - start
  let label := if group then "mutual [" ++ String.intercalate ", " names.toList ++ "]" else names[0]!
  let key := if label.toList.all (fun c => c.isAlphanum || "_-".contains c) then label else reprStr label
  IO.println s!"KAYO_BENCH\\t{names.size}\\t{key} = {cost}"
EOF
        tail -n "+$((last + 1))" "$file"
    } | lake env lean --setup "$setup" --stdin |
        awk -F '\t' '$1 == "KAYO_BENCH" {
            if (NF != 3 || $2 !~ /^[1-9][0-9]*$/ || $3 !~ / = [0-9]+$/) exit 1
            print $2 "\t" $3
            next
        }
        { print > "/dev/stderr" }'
)

report() (
    local namespace=$1 file files=() records counts
    shopt -s globstar
    for file in "$namespace.lean" "$namespace"/**/*.lean; do
        if [[ -f $file ]]; then files+=("$file"); fi
    done
    if (( ${#files[@]} == 0 )); then
        echo "No Lean proof files found for $namespace" >&2
        return 1
    fi
    "$kayo" prove lean audit . >&2 || return
    mkdir -p .lake || return
    records=$(mktemp .lake/records.XXXXXX) || return
    trap 'rm -f "$records" "${counts:-}"' EXIT
    counts=$(mktemp .lake/counts.XXXXXX) || return
    for file in "${files[@]}"; do profile "$file" "$namespace" || return; done > "$records"
    awk 'END {print "proof_loc = " NR}' "${files[@]}" || return
    awk -v counts="$counts" '{
        n += $1
        sum += $NF
        sub(/^[0-9]+\t/, "")
        key = $0
        sub(/ = [0-9]+$/, "", key)
        if (seen[key]++) { print "Duplicate measurement: " key > "/dev/stderr"; exit 1 }
        print > counts
    } END {printf "theorems = %d\nheartbeats = %.0f\n", n, sum}' "$records" || return
    mv "$counts" .lake/counts || return
    echo '[current.raw_heartbeats]'
    cat .lake/counts
)
