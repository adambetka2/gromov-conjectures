#!/bin/sh
# Replay the roots from one extension, including their transitive dependencies.
set -eu
cd "$(dirname "$0")"
module="${1:-}"
case "$module" in
  Curved) dir=42-curved-targets; lib="Gromov.$module"; audit="$dir/Gromov/$module/Audit.lean" ;;
  Rigidity) dir=76-rigidity; lib="Gromov.$module"; audit="$dir/Gromov/$module/Audit.lean" ;;
  Lifting) dir=77-microflexibility; lib="Gromov.$module"; audit="$dir/Gromov/$module/Audit.lean" ;;
  Freedom) dir=77-multiplicity; lib="Gromov.$module"; audit="$dir/Gromov/$module/Audit.lean" ;;
  Theory|Unification|Bendings) dir=tools; lib="Gromov.$module"; audit="$dir/Gromov/$module/Audit.lean" ;;
  HigherOrderPDE) dir=higher-order-pde; lib="HigherOrderPDE"; audit="$dir/Audit.lean" ;;
  *) echo "Choose Lifting, Curved, Theory, Rigidity, Unification, Bendings, Freedom or HigherOrderPDE" >&2; exit 2 ;;
esac
mkdir -p .scratch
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
