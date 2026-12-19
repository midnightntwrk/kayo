#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../../emit-lean.sh
emit ../k-in-kayo.kayo MiniKSpec
