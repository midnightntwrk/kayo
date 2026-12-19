#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../../measure-lean.sh

./generate.sh >&2
lake clean >&2
timed cold lake build
proof=CoreIrProofs/Fuel.lean
cp "$proof" .lake/Fuel.orig
trap 'cp .lake/Fuel.orig "$proof"' EXIT
sed -i 's/intro timeout/intro exhausted/; s/\[timeout\]/[exhausted]/' "$proof"
! cmp -s .lake/Fuel.orig "$proof" || exit 1
timed edit lake build
cp .lake/Fuel.orig "$proof"
trap - EXIT
lake build >&2
timed regenerate ./generate.sh
timed warm lake build
report CoreIrProofs
