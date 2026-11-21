#!/bin/bash
# setup.sh WORK
# Prepares a work directory for the reproducibility kit (Linux x86_64, needs git, python3, gcc,
# valgrind with its headers (valgrind/callgrind.h) and elan).
#   WORK/lkc        the organizers' repository at the Stage 1 commit (or LKC=<existing clone>)
#   WORK/timer-cg   the organizers' judge timer with two callgrind toggles added (timer-cg.patch)
#   WORK/gmp_generic.so  LD_PRELOAD shim forcing the timer's static GMP onto its generic code path
set -e
WORK=${1:?usage: setup.sh WORK}
KIT=$(cd "$(dirname "$0")" && pwd)
LKC_COMMIT=940f0a2ead23ef70ab1387edabb347e629111edd
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd); cd "$WORK"
export PATH=$HOME/.elan/bin:$PATH
command -v elan >/dev/null || { echo "install elan first: https://github.com/leanprover/elan"; exit 1; }
elan toolchain install leanprover/lean4:v4.33.1

if [ -n "$LKC" ]; then
  ln -sfn "$LKC" lkc
else
  [ -d lkc ] || git clone https://github.com/SAIRcompetition/lean-kernel-challenge lkc
  git -C lkc checkout -q $LKC_COMMIT
  # Mathlib-based problems need the organizers' setup step once.
  for p in fib mertens primecount; do (cd lkc/problems/$p && python3 setup.py); done
fi
echo "organizers' repository: $(git -C lkc rev-parse HEAD)"

# Callgrind timer: the judge's own timer plus CALLGRIND toggles around the timed replay.
rm -rf timer-cg; cp -r lkc/evaluation/judge/timer-kernel timer-cg; rm -rf timer-cg/.lake
(cd timer-cg && patch -p1 < "$KIT/timer-cg.patch" && lake build)
# The exporter at the judge's pin, built with the challenge toolchain as the organizers' scripts do.
REV=$(python3 -c "import json;print(json.load(open('lkc/evaluation/config.json'))['toolchain']['lean4export_rev'])")
[ -d lean4export/.git ] || git clone -q https://github.com/leanprover/lean4export.git lean4export
(cd lean4export && git checkout -q "$REV" && cp ../lkc/lean-toolchain lean-toolchain && lake build lean4export)

# GMP generic-path shim for this timer binary (addresses depend on the build).
python3 "$KIT/gmp/gen_shim.py" timer-cg/.lake/build/bin/kernel "$KIT/gmp/vec_default.txt" > gmp_generic.c
gcc -O2 -shared -fPIC -o gmp_generic.so gmp_generic.c

echo "WORK=$WORK" > "$KIT/.work"
echo "setup done: $WORK"
