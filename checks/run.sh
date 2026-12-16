#!/bin/sh
# Shared driver for the targets in checks/targets.tsv.
set -eu
cd "$(dirname "$0")/.."
lib=${1:?expected a Lean module}
dir=${2:?expected the audit directory}
root=${dir%%/*}/lean
case "${3:-here}" in
  here) statement="$dir/statement_audit.lean" ;;
  root) statement="$root/statement_audit.lean" ;;
  none) statement= ;;
  *) exit 2 ;;
esac
test -f "$dir/audit.lean"
lake build "+$lib"
mkdir -p .scratch
work=$(mktemp -d .scratch/result-audit.XXXXXX)
trap 'for f in "$work/export" "$work/axioms"; do if [ -f "$f" ]; then unlink "$f"; fi; done; rmdir "$work"' EXIT
if [ -n "$statement" ]; then
  lake env lean --root="$root" -DwarningAsError=true "$statement"
fi
lake env lean --root="$root" -DwarningAsError=true "$dir/audit.lean" > "$work/axioms"
cat "$work/axioms"
python3 - "$dir/audit.lean" "$work/axioms" <<'PY'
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
roots=$(awk '/^#print axioms / { print $3 }' "$dir/audit.lean")
lake env "$(lean --print-prefix)/bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
