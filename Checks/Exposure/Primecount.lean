module
import Entries.Primecount.Submission
meta import Lean
open Lean in
meta def vKind (ci : ConstantInfo) : String :=
  match ci with
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

open Lean in
meta def vOrig (k : Option ConstantKind) : String :=
  match k with
  | some .defn => "defn" | some .thm => "thm" | some .axiom => "axiom" | some .opaque => "opaque"
  | some .quot => "quot" | some .induct => "induct" | some .ctor => "ctor" | some .recursor => "rec"
  | none => "none"

open Lean Elab Command in
meta def vPubWalk (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut realAx : Array Name := #[]
  let mut thmAx : Nat := 0
  let mut ownDefAx : Array Name := #[]
  let mut libDefAx : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut ownDefs : Nat := 0
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let mod := match env.getModuleIdxFor? c with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "<current>"
    let own := mod.startsWith "Entries."
    match env.find? c with
    | none => missing := missing.push c
    | some ci =>
      todo := ci.type.getUsedConstants.toList ++ todo
      match ci with
      | .axiomInfo _ =>
        match getOriginalConstKind? env c with
        | some .thm => thmAx := thmAx + 1
        | some .defn | some .opaque =>
          if own then ownDefAx := ownDefAx.push c else libDefAx := libDefAx.push c
        | k => realAx := realAx.push c; if k != some .axiom then logInfo m!"axiom {c} orig kind {vOrig k}"
      | .defnInfo d =>
        if own then ownDefs := ownDefs + 1
        todo := d.value.getUsedConstants.toList ++ todo
      | .opaqueInfo d => todo := d.value.getUsedConstants.toList ++ todo
      | .inductInfo d => todo := d.ctors ++ todo
      | .ctorInfo d => todo := [d.induct] ++ todo
      | _ => pure ()
  logInfo m!"PUBWALK roots={roots} closure={seen.size} ownDefsWithBody={ownDefs} realAxioms={realAx} theoremsAsAxioms={thmAx} OWN_DEFS_AS_AXIOMS={ownDefAx} libDefsAsAxioms={libDefAx.size} {libDefAx.toList.take 15} missing={missing}"
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  unless ownDefAx.isEmpty && missing.isEmpty && realAx.all (fun a => std.contains a) do
    throwError m!"exposure check failed: own definitions seen as axioms {ownDefAx}, real axioms {realAx}, missing {missing}"

#print axioms Submission.impl_correct
run_cmd vPubWalk [`Submission.impl]
