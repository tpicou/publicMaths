#!/usr/bin/env bash
# Rebuild just the public CubeRoot module and check one theorem in AnTT.
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
deps=$(realpath "${1:-$work}")
echo "Replay directory: $work"
cd "$work"
name=GrauRibas.cubes_are_powers_of_eight
source=GrauRibas/CubeRoot.lean
mkdir GrauRibas
sed 's/\r$//' "$project/$source" > "$source"
echo "52b58c68582dcbda7796c95f45de0d25c36f521cc082e5db8a8ab6736e6bd501  $source" | sha256sum -c -

# Use separate dependency checkouts. Leave the Lean 4.34.1 project alone.
checkout() {
  local dir=$deps/$1 repo=$2 rev=$3
  if [[ ! -e "$dir" ]]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "https://github.com/$repo.git"
    git -C "$dir" fetch -q --depth 1 origin "$rev"
    git -C "$dir" -c core.autocrlf=false checkout -q --detach "$rev"
  fi
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
  git -C "$dir" diff --exit-code HEAD --
}
checkout rattle anthropics/rattle 3237c1496bb7566637d2bacf51c67d8c984d4e56
checkout mathlib leanprover-community/mathlib4 56a005855ea17e0b0958f73ec801ae140b0a1679
antt=$deps/rattle/antt
tr=$antt/mathlib/tools/translate
export PATH="$antt/target/release:$PATH"
export JOBS=2 TR_THREADS=2 LEAN_NUM_THREADS=2
(
  cd "$antt"
  rustup toolchain install nightly-2026-08-15 --profile minimal --no-self-update
  export RUSTUP_TOOLCHAIN=nightly-2026-08-15
  rustc --version
  # Keep the release overflow checks and limit compiler memory usage.
  export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
  export CARGO_PROFILE_RELEASE_OPT_LEVEL=1
  cargo build --release --locked -j 2 -p antt -p antt-core
  cargo build --release --locked --offline --manifest-path mathlib/tools/translate/Cargo.toml
  antt --version
)

cp "$deps/mathlib/lean-toolchain" .
lean --version | tee lean-version.txt
grep -q 'version 4.35.0,' lean-version.txt
mapfile -t imports < <(awk '/^import / {print $2}' "$source")
(cd "$deps/mathlib" && lake exe cache get "${imports[@]}")
mkdir -p lean/GrauRibas out
export LEAN_SYSROOT LEAN_PATH
LEAN_SYSROOT=$(lean --print-prefix)
LEAN_PATH=$work/lean:$(cd "$deps/mathlib" && lake env printenv LEAN_PATH)
lean -DautoImplicit=false -E hasSorry -o lean/GrauRibas/CubeRoot.olean "$source"
leanchecker GrauRibas.CubeRoot
printf 'import GrauRibas.CubeRoot\n#print axioms %s\n' "$name" > Audit.lean
lean Audit.lean | tee lean-axioms.txt

# Follow mathlib/tools/run.sh with the single public declaration as root.
ulimit -s hard
export LEAN_STACK_SIZE_KB=2000000
(cd "$tr/lean" && lean -c "$work/lean/Dump.c" Dump.lean &&
  leanc -O2 -o "$work/lean/dump" "$work/lean/Dump.c" dump.c)
cp -rL "$tr/base" base
(cd base && lean -o "$work/lean/TrOv.olean" TrOv.lean)
lean/dump overrides.dump -a TrOv
lean/dump lean.dump -i GrauRibas.CubeRoot -r "$name"
TR_OV="$work/overrides.dump" "$tr/target/release/tr" run \
  "$work/lean.dump" "$work/out" "$work/base" "$name"
python3 "$antt/mathlib/tools/check.py" "$work" "$antt" "$name" | tee verdict.txt
[[ -f out/fail.tsv && ! -s out/fail.tsv ]]
[[ -f left-out.tsv && ! -s left-out.tsv ]]
test -s "statements/$name.txt"
cmp "$project/antt/CubeRoot.antt" tree/src/GrauRibas/CubeRoot.antt
python3 "$project/antt/control.py" "$work" "$antt" "$name"

# Extract the same evidence on every run, omitting times and temporary paths.
{
  cat lean-version.txt lean-axioms.txt
  sha256sum "$source" tree/src/GrauRibas/CubeRoot.antt
  tail -n 2 "statements/$name.txt"
  sed -n 's/^\(PASSED: .* items\.\) The axioms.*/\1/p' verdict.txt
  cat negative/left-out.tsv
} > receipt.txt
cmp "$project/antt/receipt.txt" receipt.txt
echo "Checked the published module and matched the verification record."
