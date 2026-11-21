#!/bin/bash
# probe.sh <Probe.lean> <constant> [<constant> ...]
# Counts the kernel check `c = v` (proof Eq.refl v, v the evaluated value) for closed Nat constants
# defined in a core-Lean probe file, with the same timer, exporter and GMP generic path as count.sh.
# Used by the bug-report probes in probes/.
set -e
KIT=$(cd "$(dirname "$0")" && pwd); . "$KIT/.work"
SRC=$(realpath "$1"); shift
H=$WORK/h/probe_$(basename "$SRC" .lean); rm -rf "$H"; mkdir -p "$H/out"
cp "$SRC" "$H/Probe.lean"
export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$H/out
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
CG=$WORK/timer-cg/.lake/build/bin/kernel
EXP=$WORK/lean4export/.lake/build/bin/lean4export
cd "$H"
$LEAN -o out/Probe.olean Probe.lean
for c in "$@"; do
TOKEN=${TOKEN:-$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')}
T=LeanKernelChallengeJudge.Generated_$TOKEN.check
cat > Perf.lean <<EOT
import Probe
import Lean
set_option maxRecDepth 4000000
set_option maxHeartbeats 0
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkConst \`$c
  let v ← unsafe Lean.Meta.evalExpr Nat (Lean.mkConst \`\`Nat) lhs
  let rhs := Lean.mkNatLit v
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := \`$T, levelParams := [], type := ty, value := pf })
EOT
$LEAN -o out/Perf.olean Perf.lean
X=out/perf_$c.ndjson
$EXP Perf -- $T > "$X"
LD_PRELOAD=$WORK/gmp_generic.so valgrind --tool=callgrind --instr-atstart=no --collect-atstart=no --callgrind-out-file=out/cg_$c.out $CG --target $T "$X" > out/t_$c.txt 2>out/vg_$c.err
echo "$c cg_generic=$(grep -h "^totals:" out/cg_$c.out.1 | awk '{print $2}')"
unset TOKEN
done
