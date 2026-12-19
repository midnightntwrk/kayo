#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../../measure-lean.sh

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
cp ../spec/*.kayo .lake/leaf/
sed -i '/^pub fn parse_kayo_ok/,/^}/s/Option::None => false/Option::None => !true/' .lake/leaf/main.kayo
! cmp -s .lake/leaf/main.kayo ../spec/main.kayo || exit 1
timed leaf_emit ./generate.sh .lake/leaf/main.kayo
timed leaf_build lake build
./generate.sh >&2
trap - EXIT
lake build >&2
timed regenerate ./generate.sh
timed unchanged lake build
report KayoLangProofs
