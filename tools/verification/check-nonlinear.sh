#!/usr/bin/env bash
# Standalone replay for the pinned, locally built source.
set -euo pipefail
cd "$(dirname "$0")/../.."
lean --version
git rev-parse HEAD
git -C .lake/downstream rev-parse HEAD
shasum -a 256 nightly.patch
lake build +Gromov.Nonlinear.Cubic +Gromov.Nonlinear.ExactTwoForm
bin="$(lean --print-prefix)/bin"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
if (($# == 0)); then set -- Cubic ExactTwoForm; fi
for name in "$@"; do
  module="Gromov.Nonlinear.$name"
  case "$name" in
    Cubic) entries=(exists_exact_cubic_immersion exists_relative_cubic_lift) ;;
    ExactTwoForm) entries=(exists_exact_symplectic_immersion) ;;
    *) printf "Unknown audit group: %s\n" "$name" >&2; exit 2 ;;
  esac
  roots=()
  for entry in "${entries[@]}"; do roots+=("$module.$entry"); done
  {
    printf 'import %s\n' "$module"
    for root in "${roots[@]}"; do printf '#print axioms %s\n' "$root"; done
  } > "$work/Audit.lean"
  lake env lean -DwarningAsError=true "$work/Audit.lean" | tee "$work/$name.axioms"
  normalized="$(tr '\n\r\t' '   ' < "$work/$name.axioms" | tr -s ' ')"
  for root in "${roots[@]}"; do
    grep -Fq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" \
      <<< "$normalized"
  done
  out="$work/$name.ndjson"
  lake env "$bin/leanexport" "$module" -- "${roots[@]}" > "$out"
  test -s "$out"
  printf '%s\n' "Export roots: ${roots[*]}"
  shasum -a 256 "$out"
  for checker in leanchecker leanchecker-paranoid con-leche con-ron; do
    case "$checker" in
      leanchecker*) "$bin/$checker" --silent --from-export "$out" ;;
      *) "$bin/$checker" --verified --jobs=4 "$out" ;;
    esac
    printf 'PASS %s %s\n' "$checker" "$module"
  done
done
