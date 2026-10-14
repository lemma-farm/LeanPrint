import LeanPrint.Mathematics
import LeanPrint.Export
open Lean Meta Elab Command
structure ParentA where
  u : ℝ
structure ParentB where
  v : ℝ
structure Child extends ParentA where
  positive : 0 < u
structure Multiple extends ParentA, ParentB where
  ordered : u < v
structure Grandchild extends Child where
  bounded : u < 1

elab "#check_parents " n:ident " count " count:num : command => do
  let j ← liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo n
    let env := LeanPrint.views.addEntry (← getEnv) (`exposed ++ n, {kind := "exposed", tex := ""})
    let (j, _) ← withEnv env <| ((LeanPrint.declaration n).run {}).run {}
    pure j
  let .ok parents := j.getObjValAs? (Array Json) "parents" | throwError "Missing parents"
  unless parents.size == count.getNat do throwError "Wrong parents: {j}"
  let .ok fields := j.getObjValAs? (Array Json) "fields" | throwError "Missing fields"
  for f in fields do
    if (f.getObjValAs? Bool "parent").toOption == some false then
      let .ok type := f.getObjVal? "type" | throwError "Missing type"
      let .ok text := type.getObjValAs? String "tex" | throwError "Missing TeX"
      if (text.splitOn "toParent").length > 1 then throwError "Leaking parent projection: {f}"

attribute [tex_name "A"] ParentA
attribute [tex_name "B"] ParentB
attribute [tex_name "C"] Child
#check_parents Child count 1
#check_parents Multiple count 2
#check_parents Grandchild count 1
