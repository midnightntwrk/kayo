#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
kayo=${KAYO:-../../target/debug/kayo}
lang=../../semantics/kayo-lang
ulimit -s 65536

emit() {
    local src=$1 dir=generated/.lake/$2 root=$3
    "$kayo" lean emit "$src" --out "$dir"
    mkdir -p "$root"
    for file in "$dir"/Spec.lean "$dir"/Spec/*.lean; do
        local path=${file#"$dir"/}
        local dest=$root${path#Spec}
        if [[ $root == Spec ]]; then
            cmp -s "$file" "$dest" || cp "$file" "$dest"
            continue
        fi
        sed -e "s/^public import Spec\\./public import $root./" \
            -e 's/"axiom{}/"\\x61xiom{}/g' \
            -e "s/^namespace KayoSpec$/namespace KayoSpec.$root/" \
            -e "s/^end KayoSpec$/end KayoSpec.$root/" "$file" > "$dir/staged"
        cmp -s "$dir/staged" "$dest" || cp "$dir/staged" "$dest"
    done
}

emit "${1:-$lang/spec/main.kayo}" kayo-lang Spec
emit "$lang/corpus/33-flagship-mini-sm83.kayo" sm83 Sm83Spec
emit "$lang/corpus/34-flagship-mini-evm.kayo" evm EvmSpec
emit "../../semantics/k-in-kayo/k-in-kayo.kayo" k-in-kayo MiniKSpec
