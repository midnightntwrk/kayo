#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../../emit-lean.sh
emit "${1:-../spec/main.kayo}" Spec
