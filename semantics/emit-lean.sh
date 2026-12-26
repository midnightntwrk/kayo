#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}
ulimit -s 65536

emit() {
    if [[ -f law-proofs.toml ]]; then
        export KAYO_LEAN_LAW_ALIASES=law-proofs.toml
    else
        unset KAYO_LEAN_LAW_ALIASES
    fi
    "$kayo" prove lean emit "$1" --out . --root "$2" --sources-only
}
