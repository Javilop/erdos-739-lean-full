#!/usr/bin/env bash
# Axiom audit for every declaration in the local libraries (E739, ForcingToolkit).
# Allowed: propext, Classical.choice, Quot.sound. Modules whose last component is
# `Stubs` may use sorryAx while interfaces settle; they are reported, never hidden.
set -euo pipefail
mkdir -p logs
gen=.lake/audit
mkdir -p "$gen"
{
  echo "import Lean"
  find E739 -name '*.lean' | sort | sed -e 's#\.lean$##' -e 's#/#.#g' -e 's#^#import #'
  echo "import E739"
  cat ci/AuditBody.lean
} > "$gen/AuditAll.lean"
lake env lean "$gen/AuditAll.lean" 2>&1 | tee logs/axioms.txt
