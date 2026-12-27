#!/usr/bin/env bash
# Invoke inside a Lake environment with Mathlib available, or with LEAN_PATH set.
# The default target Kerr imports all project modules. Individual modules may
# instead be specified on the command line, e.g. bash check.sh Kerr.Area.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=1
rev=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version
lean --version | grep -Fq 'version 4.36.0,'
sha256sum lean-toolchain lakefile.toml lake-manifest.json check.sh

# Keep the dependency directories but discard old builds of this project.
IFS=: read -r -a paths <<< "${LEAN_PATH:?Run with lake env or supply a built Mathlib on LEAN_PATH}"
deps=()
for p in "${paths[@]}"; do
  [[ -d "$p" && ! -d "$p/Kerr" && ! -f "$p/Kerr.olean" ]] || continue
  deps+=("$(cd -- "$p" && pwd -P)")
  if [[ -f "$p/Mathlib/Init.olean" ]]; then
    m=$(cd -- "$p/../../../.." && pwd -P)
    if [[ -e "$m/.git" ]]; then
      actual=$(git -C "$m" rev-parse HEAD)
      echo "Mathlib commit $actual"
      [[ $actual = "$rev" ]]
    else
      echo "Mathlib source metadata unavailable. Expected $rev."
    fi
  fi
done
[[ ${#deps[@]} -gt 0 ]]

stage=$(mktemp -d "${TMPDIR:-/tmp}/kerr-check.XXXXXXXX")
mkdir -- "$stage/Kerr"
cleanup() {
  # Only direct, fixed-depth outputs in this invocation's fresh directory.
  rm -f -- "$stage"/Kerr/*.olean "$stage"/Kerr.olean "$stage"/report
  rmdir -- "$stage"/Kerr "$stage"
}
trap cleanup EXIT
export LEAN_PATH="$stage:$(IFS=:; echo "${deps[*]}")"
declare -A state
declare -a modules=()
compile() {
  local mod="$1" file dep out
  [[ $mod =~ ^Kerr(\.[A-Za-z][A-Za-z0-9_]*)?$ ]] || { echo "Bad module $mod" >&2; exit 1; }
  case "${state[$mod]-}" in
    done) return 0 ;;
    visiting) echo "Import cycle at $mod" >&2; exit 1 ;;
  esac
  state[$mod]=visiting
  file="${mod//./\/}.lean"
  [[ -f "$file" ]] || { echo "Missing $file" >&2; exit 1; }
  while read -r dep; do
    compile "$dep"
  done < <(awk '$1 == "import" && $2 ~ /^Kerr\./ { print $2 }' "$file")
  sha256sum "$file"
  if grep -nE '(^|[[:space:]])(axiom|sorry|admit|sorryAx|native_decide)([[:space:]]|$)' "$file"; then
    echo "Rejected proof placeholder, extra axiom or native decision procedure" >&2
    exit 1
  fi
  out="$stage/${file%.lean}.olean"
  lean -j1 -DwarningAsError=true -o "$out" "$file" 2>&1 | tee -a "$stage/report"
  state[$mod]=done
  modules+=("$mod")
}

if (( $# == 0 )); then set -- Kerr; fi
for mod in "$@"; do compile "$mod"; done
if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$stage/report"; then exit 1; fi
# A package prefix makes LeanChecker spawn one task per matching module.
# Replay one exact leaf module at a time to isolate the imported environments.
# Kerr.lean contains only imports and print commands. Guard this invariant.
if [[ -f "$stage/Kerr.olean" ]]; then
  if grep -vE '^(import Kerr\.[[:alnum:]]+|#print axioms Kerr\.[[:alnum:]_.]+|[[:space:]]*)$' Kerr.lean; then
    echo "Unexpected root command" >&2
    exit 1
  fi
  for file in Kerr/*.lean; do
    [[ -f "$stage/${file%.lean}.olean" ]] || { echo "Unimported module $file" >&2; exit 1; }
  done
fi
for mod in "${modules[@]}"; do
  if [[ "$mod" != Kerr ]]; then leanchecker -v "$mod"; fi
done
echo "Source checks and sequential kernel replay passed."
# Optional additional check, including transitive library dependencies.
if [[ ${KERR_FRESH:-0} == 1 && -f "$stage/Kerr.olean" ]]; then
  leanchecker -v --fresh Kerr
  echo "Fresh kernel replay including imported declarations passed."
fi
