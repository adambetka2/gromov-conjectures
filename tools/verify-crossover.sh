#!/bin/sh
# From the math checkout, run sh tools/verify-crossover.sh
set -eu
cd "$(dirname "$0")/.."
lib=Crossover
dir=tools/ym-crossover
mkdir -p .scratch
work=$(mktemp -d .scratch/crossover.XXXXXX)
trap 'rm -rf "$work"' EXIT
bin="$(lean --print-prefix)/bin"
if [ -n "${YM_LEAN_PATH:-}" ]; then
  root="$YM_LEAN_PATH"
else
  lake build YMMassGap.Lattice.MassGapTransfer
  root="$PWD/.lake/build/lib/lean"
fi
test -f "$root/YMMassGap/Lattice/MassGapTransfer.olean"
export LEAN_PATH="$PWD/$work:$root:$(lake env printenv LEAN_PATH)"
"$bin/lean" --root="$dir" -DwarningAsError=true -o "$work/Crossover.olean" "$dir/Crossover.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/StatementAudit.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/Audit.lean" > "$work/axioms"
cat "$work/axioms"
python3 - "$dir/Audit.lean" "$work/axioms" <<'PY'
import re, sys
from pathlib import Path
decls = re.findall(r"^#print axioms (\S+)", Path(sys.argv[1]).read_text(), re.M)
observed = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      Path(sys.argv[2]).read_text())
if not decls or sorted(decls) != sorted(name for name, _ in observed):
    raise SystemExit("Check audit completeness")
for name, raw in observed:
    bad = {a.strip() for a in raw.split(",") if a.strip()} - {"propext", "Classical.choice", "Quot.sound"}
    if bad:
        raise SystemExit(f"{name} has extra axioms {bad}")
print(f"Checked {len(decls)} theorem roots")
PY
roots=$(awk '/^#print axioms / { print $3 }' "$dir/Audit.lean")
"$bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
