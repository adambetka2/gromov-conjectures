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
  Theory|Unification|Bendings) dir=tools ;;
  *) echo "Choose Lifting, Curved, Theory, Rigidity, Unification, Bendings, Freedom, CurvedNonlinear, Lorentz, EqualMetrics, Physics" >&2; exit 2 ;;
esac
mkdir -p .scratch
audit="$dir/Gromov/$module/Audit.lean"
lake build "Gromov.$module"
lake env lean --root="$dir" "$audit"
roots=$(awk '/^#print axioms / { print $3 }' "$audit")
test -n "$roots"
exporter="$(lean --print-prefix)/bin/leanexport"
out=$(mktemp .scratch/export.XXXXXX)
trap 'rm -f "$out"' EXIT
# shellcheck disable=SC2086
lake env "$exporter" "Gromov.$module" -- $roots > "$out"
test -s "$out"
lake check --from-export "$out" --paranoid
