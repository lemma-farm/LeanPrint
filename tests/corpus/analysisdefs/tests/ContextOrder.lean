import LeanPrint.Mathematics
import LeanPrint.Export
open Lean Meta Elab Command

set_option linter.unusedVariables false

def ordinary (d : Nat) (hd : 3 ≤ d) (p q : Nat) (hp : 1 < p) (hq : 1 < q) : Prop := True
@[tex_name "T"] axiom ProofIndexed (h : True) : Type

def dependent (n : Nat) (h : True) (x : ProofIndexed h) (hx : True) (y : Nat) : Prop := True

elab "#context_order " n:ident " is " expected:str : command => do
  let names ← liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo n
    forallTelescope (← getConstInfo n).type fun xs _ => do
      let (ps, _) ← ((LeanPrint.contextParameters xs).run {}).run {}
      let names ← ps.mapM fun p =>
        match p.getObjValAs? String "name" with
        | .ok name => pure name
        | .error err => throwError err
      pure (String.intercalate "," names.toList)
  unless names == expected.getString do
    throwError "Expected {expected.getString}, got {names}"

#context_order ordinary is "d,p,q,hd,hp,hq"
-- x cannot cross h, and non-proof parameters keep their relative order.
-- y may cross hx, but it remains after x and hence after h.
#context_order dependent is "n,h,x,y,hx"
