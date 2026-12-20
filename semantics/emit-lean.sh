#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}
ulimit -s 65536

emit() {
    local src=$1 dir=.lake/generated/$2 root=$2
    "$kayo" lean emit "$src" --out "$dir"
    mkdir -p "$root"
    for file in "$dir"/Spec.lean "$dir"/Spec/*.lean; do
        local path=${file#"$dir"/}
        local dest=$root${path#Spec}
        if [[ $root == Spec ]]; then
            cmp -s "$file" "$dest" || cp "$file" "$dest"
            continue
        fi
        sed -e 's/\bout\.toRule\b/(KayoStepOut.toRule out)/g' \
            -e "s/^public import Spec\\./public import $root./" \
            -e "s/^namespace KayoSpec$/namespace KayoSpec.$root/" \
            -e "s/^end KayoSpec$/end KayoSpec.$root/" "$file" > "$dir/staged"
        cmp -s "$dir/staged" "$dest" || cp "$dir/staged" "$dest"
    done
}
