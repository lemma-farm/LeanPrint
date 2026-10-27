import LeanPrint.Export
open Lean Meta Elab Command Term
namespace DependentProofBinders
private def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def str (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
private def flag (j : Json) (k : String) := (j.getObjValAs? Bool k).toOption.getD false
private def arr (j : Json) := j.getArr?.toOption.getD #[]
private def leaf (text : String) : Json := Json.mkObj [("kind", toJson "presentation"), ("tex", toJson text)]
private def binder (name : String) (proof dependent : Bool) (ty body : Json) : Json :=
  Json.mkObj [("kind", toJson "forall"), ("name", toJson name), ("id", toJson name),
    ("nameTex", toJson name), ("bindingTex", toJson (name ++ " : " ++ str ty "tex")),
    ("isProp", toJson proof), ("instance", toJson false), ("dependent", toJson dependent),
    ("type", ty), ("body", body)]
private def names (tree : Json) : Array String :=
  (arr (field tree "bindings")).map (fun b => str b "name")

run_cmd do
  let source := binder "h" true true (leaf "P")
    (binder "x" false true (leaf "B(h)") (leaf "A(h,x)"))
  let tree := LeanPrint.Document.logicalTree source
  unless str tree "scopeKind" == "universal" && names tree == #["h", "x"] &&
      field tree "premises" == Json.null do
    throwError "Dependent proof/carrier lost its visible scope: {tree}"
  -- An ordinary hypothesis still is a premise, followed by a separate named
  -- proof index. Neither may swallow the other's role.
  let mixed := binder "hp" true false (leaf "P") source
  let mixedTree := LeanPrint.Document.logicalTree mixed
  unless str mixedTree "scopeKind" == "assumption" &&
      (arr (field mixedTree "premises")).size == 1 &&
      str (field mixedTree "body") "scopeKind" == "universal" do
    throwError "Proof-independent premise or dependent continuation changed"
  -- Grouped proofs cannot use an authored summary to hide a referenced name.
  let grouped := source.setObjVal! "binderGroup"
    (Json.mkObj [("count", toJson (2 : Nat)), ("tex", toJson "compact summary")])
  unless LeanPrint.Document.logicalTree grouped == tree do
    throwError "A compact group hid a dependent proof index"
  -- A proof-valued typeclass dependency used only by hidden elaboration must
  -- not introduce an implementation name into mathematical prose.
  let hiddenBody := (leaf "norm(f)").setObjVal! "fragments"
    (toJson #[Json.mkObj [("kind", toJson "text"), ("tex", toJson "norm(f)")]])
  let hidden := (binder "inst" true true (leaf "1 ≤ p") hiddenBody)
    |>.setObjVal! "instance" (toJson true)
  unless str (LeanPrint.Document.logicalTree hidden) "scopeKind" == "assumption" do
    throwError "Hidden proof instance leaked an implementation name"
  let namedBody := (leaf "A(h)").setObjVal! "fragments" (toJson #[Json.mkObj
    [("kind", toJson "reference"), ("target", Json.mkObj [("bindingId", toJson "h")]),
      ("children", toJson #[Json.mkObj [("kind", toJson "text"), ("tex", toJson "h")]])]])
  let named := (binder "h" true true (leaf "P") namedBody)
    |>.setObjVal! "instance" (toJson true)
  unless str (LeanPrint.Document.logicalTree named) "scopeKind" == "universal" do
    throwError "Visible proof instance lost its binder"
  let dataInstance := (binder "h" false true (leaf "T") namedBody)
    |>.setObjVal! "instance" (toJson true)
  unless str (LeanPrint.Document.logicalTree dataInstance) "scopeKind" == "universal" do
    throwError "Visible data instance lost its binder"
  let hiddenData := (binder "inst" false true (leaf "T") hiddenBody)
    |>.setObjVal! "instance" (toJson true)
  unless str (LeanPrint.Document.logicalTree hiddenData) "scopeKind" == "assumption" do
    throwError "Hidden data instance leaked its implementation name"
  let decorated := LeanPrint.Document.decorate
    (Json.mkObj [("kind", toJson "theorem"), ("type", grouped)])
  let retained := field decorated "type"
  let .obj fields := grouped | throwError "Bad fixture"
  for (key, value) in fields.toList do
    unless field retained key == value do throwError "Original source changed at {key}"

-- Actual elaborated binders, including shadowing, are tested in compact mode;
-- synthetic role flags alone do not test the exporter that produces them.
set_option LeanPrint.compact true
run_elab do
  for term in #[
      (← `(∀ (P : Prop) (A : P → Nat) (h k : P), A h = A k)),
      (← `(∀ (P : Prop) (B : P → Type) (h : P) (x : B h), x = x)),
      (← `(∀ (P : Prop) (A : P → Nat) (_ : P) (h : P), A h = A h)),
      (← `(∀ (P : Prop) (B : P → Type) (h : P), ∀ (h : B h), h = h))] do
    let e ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let (raw, _) ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run {}
    let mut cursor := raw
    let mut found := false
    while str cursor "kind" == "forall" do
      if flag cursor "isProp" && flag cursor "dependent" then
        found := true
        if (str cursor "bindingTex").isEmpty then
          throwError "Compact export erased a dependent proof binding: {cursor}"
        let logical := LeanPrint.Document.logicalTree cursor
        unless str logical "scopeKind" == "universal" do
          throwError "Referenced proof classified as anonymous premise: {logical}"
      cursor := field cursor "body"
    unless found do throwError "Fixture failed to exercise a dependent proof binder"
end DependentProofBinders
