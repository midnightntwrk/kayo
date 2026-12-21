#!/usr/bin/env bash
kayo=${KAYO:-../../../target/debug/kayo}
ulimit -s 65536

relocate_lean() {
    local root=$1
    sed -e 's/\bout\.toRule\b/(KayoStepOut.toRule out)/g' \
        -e "s/^public import Spec\\./public import $root./" \
        -e "s/^namespace KayoSpec$/namespace KayoSpec.$root/" \
        -e "s/^end KayoSpec$/end KayoSpec.$root/" "$2"
}

emit() {
    local src=$1 dir=.lake/generated/$2 root=$2
    local aliases=KayoLangProofs/LawAliases.lean
    if [[ $root == Spec && -f law-proofs.toml ]]; then
        KAYO_LEAN_LAW_ALIASES=law-proofs.toml "$kayo" lean emit "$src" --out "$dir"
        cmp -s "$dir/.kayo-law-aliases" "$aliases" || cp "$dir/.kayo-law-aliases" "$aliases"
    else
        "$kayo" lean emit "$src" --out "$dir"
    fi
    [[ -s $dir/.kayo-generated && -r $dir/.kayo-generated ]] || return 1
    mkdir -p "$root"
    local path file manifest=$root/.kayo-generated
    while IFS= read -r path; do
        [[ $path == Spec.lean || $path =~ ^Spec/[A-Za-z0-9]+\.lean$ ]] || return 1
        file=$dir/$path
        local dest=$root${path#Spec}
        if [[ $root == Spec ]]; then
            cmp -s "$file" "$dest" || cp "$file" "$dest"
            continue
        fi
        relocate_lean "$root" "$file" > "$dir/staged"
        cmp -s "$dir/staged" "$dest" || cp "$dir/staged" "$dest"
    done < <(printf '%s\n' Spec.lean; cat "$dir/.kayo-generated")
    if [[ -f $manifest ]]; then
        while IFS= read -r path; do
            [[ $path =~ ^Spec/[A-Za-z0-9]+\.lean$ ]] || return 1
            if ! grep -Fxq -- "$path" "$dir/.kayo-generated"; then
                rm -f -- "$root${path#Spec}"
            fi
        done < "$manifest"
    fi
    cmp -s "$dir/.kayo-generated" "$manifest" || cp "$dir/.kayo-generated" "$manifest"
}
