#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd .. && sha256sum --check lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked Mathlib cache is missing its compiled root.' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py --test
