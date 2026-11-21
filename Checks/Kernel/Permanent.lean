module
import Entries.Permanent.Submission
meta import Lean

set_option maxRecDepth 4000000
set_option maxHeartbeats 0
-- case 0 n=0 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 0)
  let rhs := Lean.mkNatLit 1
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c0, levelParams := [], type := ty, value := pf })
  logInfo "case 0 ok"
-- case 1 n=1 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 1)
  let rhs := Lean.mkNatLit 1
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c1, levelParams := [], type := ty, value := pf })
  logInfo "case 1 ok"
-- case 2 n=2 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 2)
  let rhs := Lean.mkNatLit 1
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c2, levelParams := [], type := ty, value := pf })
  logInfo "case 2 ok"
-- case 3 n=12345 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 12345)
  let rhs := Lean.mkNatLit 1
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c3, levelParams := [], type := ty, value := pf })
  logInfo "case 3 ok"
-- case 4 n=25769803783 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 25769803783)
  let rhs := Lean.mkNatLit 18
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c4, levelParams := [], type := ty, value := pf })
  logInfo "case 4 ok"
-- case 5 n=42949685305 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 42949685305)
  let rhs := Lean.mkNatLit 39
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c5, levelParams := [], type := ty, value := pf })
  logInfo "case 5 ok"
-- case 6 n=51539607651 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 51539607651)
  let rhs := Lean.mkNatLit 48
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c6, levelParams := [], type := ty, value := pf })
  logInfo "case 6 ok"
-- case 7 n=68719480978 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 68719480978)
  let rhs := Lean.mkNatLit 64
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c7, levelParams := [], type := ty, value := pf })
  logInfo "case 7 ok"
