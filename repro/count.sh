#!/bin/bash
# count.sh <problem> <Submission.lean> <n> [<n> ...]
# For each input n: builds the judge-shaped target theorem `impl n = v` (proof Eq.refl v), exports it
# with lean4export, and counts the timed replay window with callgrind twice:
#   cg_native   GMP on the code path valgrind's CPU model selects
#   cg_generic  GMP forced onto its generic (fat default) code path, which the public board follows (H2)
# The target declaration name is random per run, as in the judge (H1); set TOKEN=<24 hex digits> to fix it.
# Uses Lean v4.33.1, the judge's toolchain. Run setup.sh first.
set -e
KIT=$(cd "$(dirname "$0")" && pwd); . "$KIT/.work"
PROB=$1; SUB=$(realpath "$2"); shift 2
H=$WORK/h/$PROB; rm -rf "$H"; mkdir -p "$H/out"
cp "$WORK/lkc/problems/$PROB/Spec.lean" "$H/Spec.lean"; cp "$SUB" "$H/Submission.lean"
export PATH=$HOME/.elan/bin:$PATH
LP=$(cd "$WORK/lkc/problems/$PROB" && lake env printenv LEAN_PATH 2>/dev/null || true)
export LEAN_PATH=${LP:+$LP:}$H/out
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
CG=$WORK/timer-cg/.lake/build/bin/kernel
EXP=$WORK/lean4export/.lake/build/bin/lean4export
TOKEN=${TOKEN:-$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')}
T=LeanKernelChallengeJudge.Generated_$TOKEN.check
cd "$H"
$LEAN -o out/Spec.olean Spec.lean
$LEAN -o out/Submission.olean Submission.lean
echo "problem=$PROB submission_md5=$(md5sum Submission.lean | cut -c1-8) token=$TOKEN $(valgrind --version)"
S1=0; S2=0
for n in "$@"; do
cat > Perf.lean <<EOT
import Submission
import Lean
set_option maxRecDepth 4000000
set_option maxHeartbeats 0
open Lean Meta Elab in
run_meta do
  let implC := Lean.mkConst \`\`Submission.impl
  let lhs := Lean.mkApp implC (Lean.mkNatLit $n)
  let out ← whnf (← inferType implC).bindingBody!
  let outIsInt := out.isConstOf \`\`Int
  let v ← unsafe Lean.Meta.evalExpr (if outIsInt then Int else Nat) out lhs
  let rhs := if outIsInt then (if (unsafeCast v : Int) < 0 then Lean.mkApp (Lean.mkConst \`\`Int.negSucc) (Lean.mkNatLit ((-(unsafeCast v : Int)).toNat - 1)) else Lean.mkApp (Lean.mkConst \`\`Int.ofNat) (Lean.mkNatLit (unsafeCast v : Int).toNat)) else Lean.mkNatLit (unsafeCast v : Nat)
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := \`$T, levelParams := [], type := ty, value := pf })
EOT
$LEAN -o out/Perf.olean Perf.lean
X=out/perf_$n.ndjson
$EXP Perf -- $T > "$X"
valgrind --tool=callgrind --instr-atstart=no --collect-atstart=no --callgrind-out-file=out/cgn_$n.out $CG --target $T "$X" > out/tn_$n.txt 2>out/vgn_$n.err
c1=$(grep -h "^totals:" out/cgn_$n.out.1 | awk '{print $2}')
LD_PRELOAD=$WORK/gmp_generic.so valgrind --tool=callgrind --instr-atstart=no --collect-atstart=no --callgrind-out-file=out/cgg_$n.out $CG --target $T "$X" > out/tg_$n.txt 2>out/vgg_$n.err
c2=$(grep -h "^totals:" out/cgg_$n.out.1 | awk '{print $2}')
echo "n=$n cg_native=$c1 cg_generic=$c2"
S1=$((S1+c1)); S2=$((S2+c2))
done
echo "SUM cg_native=$S1 cg_generic=$S2"
