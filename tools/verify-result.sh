#!/bin/sh
# Shared driver for the module-specific verification commands in tools/.
set -eu
cd "$(dirname "$0")/.."
lib=${1:?expected a Lean module}
dir=${2:?expected the directory with StatementAudit.lean and Audit.lean}
root=${dir%%/*}
test -f "$dir/StatementAudit.lean"
test -f "$dir/Audit.lean"
lake build "$lib"
mkdir -p .scratch
work=$(mktemp -d .scratch/result-audit.XXXXXX)
trap 'for f in "$work/export" "$work/axioms"; do if [ -f "$f" ]; then unlink "$f"; fi; done; rmdir "$work"' EXIT
lake env lean --root="$root" -DwarningAsError=true "$dir/StatementAudit.lean"
lake env lean --root="$root" -DwarningAsError=true "$dir/Audit.lean" > "$work/axioms"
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
lake env "$(lean --print-prefix)/bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
