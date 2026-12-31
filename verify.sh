#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Catch a placeholder even when it appears in a module omitted from the root.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' \
    AsymptoticHadwiger.lean AsymptoticHadwiger/*.lean; then
  echo "Disallowed proof shortcut in project sources" >&2
  exit 1
fi
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v AsymptoticHadwiger
