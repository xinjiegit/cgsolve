#!/bin/bash
# Build the two solver variants of the column-order study (run after ../../../build.sh).
#
#   experiments/apple/column_order/build.sh      -> build/column_order/{natural,dump}/
#
# natural: the release solver without the column sort (natural_order.patch), with its
#          direct reference build; this is the build measured in results/apple/column_order/.
# dump:    the release solver, unchanged except that it writes its column permutation to
#          $CG_DUMP_ORDER (dump_order.patch); its solutions equal the release build's.
# The patches are applied to copies; the measured sources in solver/apple are not touched.
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=experiments/apple/column_order
out=build/column_order
H=experiments/apple/harness
BASE=(-std=c++20 -O3 -mcpu=apple-m4 -fno-fast-math -ffp-contract=off -Wno-deprecated-declarations)
[ -x build/baselines/lu ] || { echo "run ./build.sh first (needs build/baselines)" >&2; exit 2; }

build_tree() {  # <source dir> <driver.cpp> <output dir> [extra include dirs...]
  local src=$1 drv=$2 dst=$3; shift 3
  local inc=(-I"$src"); for d in "$@"; do inc+=(-I"$d"); done
  mkdir -p "$dst"
  clang++ "${BASE[@]}" "${inc[@]}" -funroll-loops -DCG_FLOAT32_ONLY -c "$src/solver.cpp" -o "$dst/solver32.o"
  clang++ "${BASE[@]}" "${inc[@]}" -DCG_FLOAT64_ONLY -c "$src/solver.cpp" -o "$dst/solver64.o"
  clang++ "${BASE[@]}" "${inc[@]}" -c "$drv" -o "$dst/driver.o"
  clang++ "${BASE[@]}" "$dst/solver32.o" "$dst/solver64.o" "$dst/driver.o" -o "$dst/bench"
  echo "built $dst/bench"
}

for variant in natural dump; do
  rm -rf "$out/$variant"; mkdir -p "$out/$variant/src"
  cp -R solver "$out/$variant/src/solver"
  patch -s -p1 -d "$out/$variant/src" < "$here/${variant}_order.patch"
  for p in 32 64; do
    build_tree "$out/$variant/src/solver/apple/float$p" "$H/driver.cpp" "$out/$variant/float$p" "$H"
  done
  # Vendor baselines are those of the main build (program_path expects <build>/baselines).
  ln -sfn "$PWD/build/baselines" "$out/$variant/baselines"
done
for p in 32 64; do
  src=$out/natural/src/solver/apple/reference/float$p
  build_tree "$src" "$src/driver.cpp" "$out/natural/reference$p"
done
