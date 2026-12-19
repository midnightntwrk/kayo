#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../../emit-lean.sh
emit ../corpus/33-flagship-mini-sm83.kayo Sm83Spec
emit ../corpus/34-flagship-mini-evm.kayo EvmSpec
