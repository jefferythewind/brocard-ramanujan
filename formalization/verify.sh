#!/usr/bin/env bash
# Fresh source check on a machine with elan, Python 3.10+, Git, curl and a C toolchain.
set -eu -o pipefail
cd "$(dirname "$0")"
root=$PWD
scratch=$(mktemp -d "${TMPDIR:-/tmp}/weighted-inputs.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
case "${1:-full}" in
    full) mode=full ;;
    bridge) mode=bridge ;;
    *) echo 'Usage: bash verify.sh [full|bridge]' >&2; exit 2 ;;
esac
mathrev=d13f23b723b8a846827a245b89c10fc7d3f11612
oairev=d8a83e95f2784780115951f4e26343f0de305676
tarrev=72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf
fetch_revision() {
    local dest=$1 repo=$2 rev=$3
    git init --quiet "$dest"
    git -C "$dest" config core.autocrlf false
    git -C "$dest" remote add origin "https://github.com/${repo}.git"
    git -C "$dest" fetch --quiet --depth=1 --filter=blob:none origin "$rev"
    test "$(git -C "$dest" rev-parse FETCH_HEAD)" = "$rev"
}
lean --version
fetch_revision "$scratch/mathlib" leanprover-community/mathlib4 "$mathrev"
git -C "$scratch/mathlib" checkout --quiet --detach "$mathrev"
(
  cd "$scratch/mathlib"
  # shellcheck disable=SC2046
  lake exe cache get $(cat "$root/mathlib-roots.txt")
)
fetch_revision "$scratch/oai" openai/math "$oairev"
python3 -I - "$scratch/oai" "$oairev" <<'PY'
import json, subprocess, sys
files = ['lean/'+p for p in json.load(open('pins.json')) if p.startswith('OAI/')]
subprocess.run(['git','-C',sys.argv[1],'checkout','--quiet',sys.argv[2],'--',*files],check=True)
PY
flags=(--mathlib "$scratch/mathlib" --oai "$scratch/oai/lean" --jobs "${JOBS:-3}" --replay)
if [ "$mode" = full ]; then
  fetch_revision "$scratch/tariolle" Tariolle/brocard-ramanujan "$tarrev"
  git -C "$scratch/tariolle" checkout --quiet "$tarrev" -- lean/KernelSmall.lean lean/KernelSound.lean lean/make_certificate.py
  flags+=(--tariolle "$scratch/tariolle/lean")
else
  flags+=(--bridge)
fi
python3 -I verify.py "${flags[@]}"
