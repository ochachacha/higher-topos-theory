#!/usr/bin/env bash
set -euo pipefail
script_dir="$(cd "$(dirname "$0")" && pwd)"
cd "$script_dir/../.."
work="$PWD/.lake/2964-handoff"
pdf="$PWD/../../.tools/HTT.pdf"
if [[ "$script_dir" != "$work" ]]; then
  mkdir -p "$work/staged"
  for name in AccessibleFunctorCompactTransport.lean AccessibleFunctorSmallSlices.lean \
      AccessibleFunctorSmallGeneration.lean AccessibleFunctorIndExtension.lean \
      OriginalIndMapWitness.lean PublicImports.lean AxiomAudit.lean; do
    cp "$script_dir/$name" "$work/staged/$name"
  done
  cp "$script_dir/prepare-staged.py" "$work/prepare-staged.py"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

logged() {
  local log="$1"
  shift
  {
    printf '%q ' "$@"
    printf '\n'
    "$@"
    printf 'Exit code 0\n'
  } > "$work/$log" 2>&1
}

logged default-book.log lake --wfail build
logged original-map-witness.log lake env lean -DwarningAsError=true Examples/AccessibleFunctorFiberTransport.lean
logged original-comma-witness.log lake env lean -DwarningAsError=true Examples/AccessibleFunctorPresentations.lean
logged public-imports.log lake env lean -DwarningAsError=true tests/AccessibleFunctorFiberTransportImports.lean
logged public-presentation-imports.log lake env lean -DwarningAsError=true tests/AccessibleFunctorPresentationsImports.lean
logged standalone-axiom-audit.log lake env lean -DwarningAsError=true tests/AxiomAudit.lean
python3 tools/check_source_index.py - < "$pdf" > "$work/official-pdf-ledger.log"
logged staged-manifest.log python3 "$work/prepare-staged.py"
export LEAN_PATH="$(cat "$work/staged-lean-path")"
logged staged-compact-transport.log lean -DwarningAsError=true \
  -o "$work/staged/lib/AccessibleFunctorCompactTransport.olean" "$work/staged/AccessibleFunctorCompactTransport.lean"
logged staged-small-slices.log lean -DwarningAsError=true \
  -o "$work/staged/lib/AccessibleFunctorSmallSlices.olean" "$work/staged/AccessibleFunctorSmallSlices.lean"
logged staged-small-generation.log lean -DwarningAsError=true \
  -o "$work/staged/lib/AccessibleFunctorSmallGeneration.olean" "$work/staged/AccessibleFunctorSmallGeneration.lean"
logged staged-ind-equivalence.log lean -DwarningAsError=true \
  -o "$work/staged/lib/AccessibleFunctorIndExtension.olean" "$work/staged/AccessibleFunctorIndExtension.lean"
logged staged-original-map-witness.log lean -DwarningAsError=true "$work/staged/OriginalIndMapWitness.lean"
logged staged-public-imports.log lean -DwarningAsError=true "$work/staged/PublicImports.lean"
logged staged-axiom-audit.log lean -DwarningAsError=true "$work/staged/AxiomAudit.lean"
