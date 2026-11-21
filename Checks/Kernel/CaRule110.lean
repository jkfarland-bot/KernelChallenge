module
import Entries.CaRule110.Submission
meta import Lean

set_option maxRecDepth 4000000
set_option maxHeartbeats 0
-- case 0 n=0 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 0)
  let rhs := Lean.mkNatLit 107305094107557474440753697998989329767065677312837912945035588525189802143177
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c0, levelParams := [], type := ty, value := pf })
  logInfo "case 0 ok"
-- case 1 n=1 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 1)
  let rhs := Lean.mkNatLit 6969010326573466830440328529578174795377948338440711308618748034968698869113
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c1, levelParams := [], type := ty, value := pf })
  logInfo "case 1 ok"
-- case 2 n=2 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 2)
  let rhs := Lean.mkNatLit 16718720743133538757112998172603944622720253315160261824865689572250194496081
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c2, levelParams := [], type := ty, value := pf })
  logInfo "case 2 ok"
-- case 3 n=12345 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 12345)
  let rhs := Lean.mkNatLit 114802154565876272880042292851319396489646037328108647778901110783369181586161
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c3, levelParams := [], type := ty, value := pf })
  logInfo "case 3 ok"
-- case 4 n=8589934597 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 8589934597)
  let rhs := Lean.mkNatLit 47739299733066029887565063234374736207527635710867046865372525122762914072527
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c4, levelParams := [], type := ty, value := pf })
  logInfo "case 4 ok"
-- case 5 n=17179869961 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 17179869961)
  let rhs := Lean.mkNatLit 2537365093797333862750665750175086075141930076383179391631972594385691334719
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c5, levelParams := [], type := ty, value := pf })
  logInfo "case 5 ok"
-- case 6 n=34359750713 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 34359750713)
  let rhs := Lean.mkNatLit 14187233201684723635387341281336133242456274392051966412101673913461649683353
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c6, levelParams := [], type := ty, value := pf })
  logInfo "case 6 ok"
