module
import Entries.Partition.Submission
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
-- case 2 n=5 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 5)
  let rhs := Lean.mkNatLit 7
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c2, levelParams := [], type := ty, value := pf })
  logInfo "case 2 ok"
-- case 3 n=10 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 10)
  let rhs := Lean.mkNatLit 42
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c3, levelParams := [], type := ty, value := pf })
  logInfo "case 3 ok"
-- case 4 n=14 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 14)
  let rhs := Lean.mkNatLit 135
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c4, levelParams := [], type := ty, value := pf })
  logInfo "case 4 ok"
-- case 5 n=18 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 18)
  let rhs := Lean.mkNatLit 385
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c5, levelParams := [], type := ty, value := pf })
  logInfo "case 5 ok"
-- case 6 n=24 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 24)
  let rhs := Lean.mkNatLit 1575
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c6, levelParams := [], type := ty, value := pf })
  logInfo "case 6 ok"
-- case 7 n=30 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 30)
  let rhs := Lean.mkNatLit 5604
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c7, levelParams := [], type := ty, value := pf })
  logInfo "case 7 ok"
-- case 8 n=36 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 36)
  let rhs := Lean.mkNatLit 17977
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c8, levelParams := [], type := ty, value := pf })
  logInfo "case 8 ok"
