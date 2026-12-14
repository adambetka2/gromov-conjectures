#!/bin/sh
# Export the specified roots and their transitive dependencies for replay.
set -eu
cd "$(dirname "$0")"
./bootstrap.sh
mkdir -p .scratch
lake env lean --root=77-microflexibility 77-microflexibility/Audit.lean
roots=$(awk '/^#print axioms / { print $3 }' 77-microflexibility/Audit.lean)
test -n "$roots"
exporter="$(lean --print-prefix)/bin/leanexport"
out=$(mktemp .scratch/export.XXXXXX)
trap 'rm "$out"' EXIT
# Lean's export format treats the space-separated names after -- as roots.
# shellcheck disable=SC2086
lake env "$exporter" Gromov -- $roots > "$out"
test -s "$out"
lake check --from-export "$out" --paranoid
