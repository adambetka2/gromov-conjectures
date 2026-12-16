#!/bin/sh
# Replay the roots from one extension, including their transitive dependencies.
set -eu
cd "$(dirname "$0")"
module="${1:-}"
case "$module" in
  Curved) dir=42-curved-targets ;;
  Rigidity) dir=76-rigidity ;;
  Lifting) dir=77-microflexibility ;;
  Freedom) dir=77-multiplicity ;;
  CurvedNonlinear) dir=42-curved-nonlinear ;;
  Lorentz) dir=lorentzian-lifting ;;
  EqualMetrics) dir=78-equal-metrics ;;
  Physics) dir=physics-constraints ;;
  LocalDecomp) dir=local-and-decomp ;;
  HigherOrderPDE) dir=higher-order-pde ;;
  YMMassGap) dir=ym-mass-gap ;;
  Theory|Unification|Bendings) dir=tools ;;
  *) echo "Choose Lifting, Curved, Theory, Rigidity, Unification, Bendings, Freedom, CurvedNonlinear, Lorentz, EqualMetrics, Physics, LocalDecomp, HigherOrderPDE, YMMassGap" >&2; exit 2 ;;
esac
mkdir -p .scratch
lib="Gromov.$module"
audit="$dir/Gromov/$module/Audit.lean"
case "$module" in
  LocalDecomp) audit="$dir/Audit.lean" ;;
  HigherOrderPDE|YMMassGap) lib="$module"; audit="$dir/Audit.lean" ;;
esac
lake build "$lib"
lake env lean --root="$dir" "$audit"
roots=$(awk '/^#print axioms / { print $3 }' "$audit")
test -n "$roots"
exporter="$(lean --print-prefix)/bin/leanexport"
out=$(mktemp .scratch/export.XXXXXX)
trap 'rm -f "$out"' EXIT
# shellcheck disable=SC2086
lake env "$exporter" "$lib" -- $roots > "$out"
test -s "$out"
lake check --from-export "$out" --paranoid
