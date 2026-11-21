module
import Entries.Sha256.Submission
meta import Lean

set_option maxRecDepth 4000000
set_option maxHeartbeats 0
-- case 0 n=0 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 0)
  let rhs := Lean.mkNatLit 27334803785188958068037922027699185824404575489726623672062487124417703403432
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c0, levelParams := [], type := ty, value := pf })
  logInfo "case 0 ok"
-- case 1 n=1 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 1)
  let rhs := Lean.mkNatLit 27379679292860465656072599176288633995364524291909239988895548842915624280009
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c1, levelParams := [], type := ty, value := pf })
  logInfo "case 1 ok"
-- case 2 n=2 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 2)
  let rhs := Lean.mkNatLit 27424554800531973244107276324878082166664755461012794769173538424771603816426
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c2, levelParams := [], type := ty, value := pf })
  logInfo "case 2 ok"
-- case 3 n=12345 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 12345)
  let rhs := Lean.mkNatLit 2362469608228912460035779750995705586588849364615294965947008435457072600833
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c3, levelParams := [], type := ty, value := pf })
  logInfo "case 3 ok"
-- case 4 n=17179869961 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 17179869961)
  let rhs := Lean.mkNatLit 113468285384658426022563296841906972746502052647461884593839835857189848610850
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c4, levelParams := [], type := ty, value := pf })
  logInfo "case 4 ok"
-- case 5 n=137438965817 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 137438965817)
  let rhs := Lean.mkNatLit 76791795676741843450703620122326383268882037207212191664253245757378817013964
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c5, levelParams := [], type := ty, value := pf })
  logInfo "case 5 ok"
-- case 6 n=2199023255651 
open Lean Meta Elab in
run_meta do
  let lhs := Lean.mkApp (Lean.mkConst ``Submission.impl) (Lean.mkNatLit 2199023255651)
  let rhs := Lean.mkNatLit 102690483502290962224964378159876813412223012152642078318083939779879397820765
  let ty ← mkEq lhs rhs
  let pf ← mkEqRefl rhs
  Lean.addDecl (.thmDecl { name := `VCheck.c6, levelParams := [], type := ty, value := pf })
  logInfo "case 6 ok"
