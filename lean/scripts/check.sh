#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then exec python3 -B scripts/audit.py --test; fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
    echo 'The linked package cache is incomplete.' >&2
    exit 1
  fi
  lake exe cache get
fi
lake --no-cache build RegistrySolution
python3 -B scripts/audit.py
printf '%s\n' 'PASS. Lean build and axiom audit.'
