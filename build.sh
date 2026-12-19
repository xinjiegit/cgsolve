#!/bin/bash
# Build everything for the Apple M4 Pro experiments.
#
#   ./build.sh            optimized build into build/
#   ./build.sh ubsan      the same programs with -fsanitize=undefined into build-ubsan/
#
# Compiler flags are those recorded for the measured campaign (Apple clang 21.0.0,
# macOS 26.5). FMAs are written explicitly in the sources; contraction and fast-math
# are disabled. Each solver tree builds both precisions (solver32.o, solver64.o); the
# float32 tree is used for float32 problems and the float64 tree for float64 problems.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-release}
case "$mode" in
  release) out=build; extra=() ;;
  ubsan)   out=build-ubsan; extra=(-fsanitize=undefined -fno-sanitize-recover=undefined) ;;
  *) echo "usage: $0 [release|ubsan]" >&2; exit 2 ;;
esac

H=experiments/apple/harness
BASE=(-std=c++20 -O3 -mcpu=apple-m4 -fno-fast-math -ffp-contract=off -Wno-deprecated-declarations ${extra[@]+"${extra[@]}"})

build_tree() {  # <source dir> <driver.cpp> <output dir> [extra include dirs...]
  local src=$1 drv=$2 dst=$3; shift 3
  local inc=(-I"$src"); for d in "$@"; do inc+=(-I"$d"); done
  mkdir -p "$dst"
  clang++ "${BASE[@]}" "${inc[@]}" -funroll-loops -DCG_FLOAT32_ONLY -c "$src/solver.cpp" -o "$dst/solver32.o"
  clang++ "${BASE[@]}" "${inc[@]}" -DCG_FLOAT64_ONLY -c "$src/solver.cpp" -o "$dst/solver64.o"
  clang++ "${BASE[@]}" "${inc[@]}" -c "$drv" -o "$dst/driver.o"
  ar rcs "$dst/libstableqr.a" "$dst/solver32.o" "$dst/solver64.o"
  clang++ "${BASE[@]}" "$dst/solver32.o" "$dst/solver64.o" "$dst/driver.o" -o "$dst/bench"
  echo "built $dst/bench"
}

# Our solver (library + benchmark driver), one tree per precision.
for p in 32 64; do
  build_tree solver/apple/float$p "$H/driver.cpp" "$out/float$p" "$H"
done

# Direct (unblocked) reference: control for the bit-identity check. Unmodified sources,
# including their own driver, exactly as used in the qualification of the measured build.
for p in 32 64; do
  build_tree solver/apple/reference/float$p solver/apple/reference/float$p/driver.cpp "$out/reference$p"
done

# Default-setting vendor baselines (accuracy study, LU timing) and the exact residual helper.
mkdir -p "$out/baselines"
BL=(-std=c++20 -O3 -fno-fast-math -ffp-contract=off -Wno-deprecated-declarations ${extra[@]+"${extra[@]}"} -I"$H")
clang++ "${BL[@]}" "$H/standard.cpp" -framework Accelerate -o "$out/baselines/standard"
clang++ "${BL[@]}" "$H/lu.cpp" -framework Accelerate -o "$out/baselines/lu"
clang++ -std=c++20 -O2 -fno-fast-math -ffp-contract=off ${extra[@]+"${extra[@]}"} "$H/exact_residual.cpp" -o "$out/baselines/exact_residual"
echo "built $out/baselines/{standard,lu,exact_residual}"

# Conditioning tools (Table tab:premise, Table tab:test-matrices).
mkdir -p "$out/conditioning"
clang++ -std=c++20 -O2 -fno-fast-math -ffp-contract=off ${extra[@]+"${extra[@]}"} -I"$H" \
  experiments/conditioning/certified/condition_v2.cpp -o "$out/conditioning/condition_v2"
clang++ -std=c++20 -O2 -fno-fast-math -ffp-contract=off ${extra[@]+"${extra[@]}"} \
  experiments/conditioning/svd/svd.cpp -framework Accelerate -o "$out/conditioning/svd"
echo "built $out/conditioning/{condition_v2,svd}"

# API tests of the public entry points (both trees).
mkdir -p "$out/tests"
for p in 32 64; do
  clang++ "${BASE[@]}" -Isolver/apple/float$p tests/api_test.cpp "$out/float$p/solver32.o" "$out/float$p/solver64.o" \
    -o "$out/tests/api_test$p"
done
echo "built $out/tests/api_test{32,64}"
