#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
modules=$(awk '/^import / { print $2 }' tools/Integration.lean)
test -n "$modules"
# Each import corresponds to a Lake module.
lake build $modules
lake env lean -DwarningAsError=true tools/Integration.lean
