import LeanPrint.Compiler
import LeanPrint.Presentation

open Lean Meta Elab Command LeanPrint
set_option linter.unusedVariables false
set_option linter.overlappingInstances false
set_option warn.classDefReducibility false

/- Actual exporter regressions require the native introduction-certificate
hook and typed-reference binder roles. Callback-only tests cannot establish
these scope properties. Both actions use the same fixed normed group. -/
namespace CompatibleActionRoleExports

theorem earlier (E : Type*) [NormedAddCommGroup E]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ E] : m = m := rfl

theorem later (E : Type*) [NormedAddCommGroup E]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ E] : n = n := rfl

theorem differentCarriers (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ F] : m = m := rfl

def returned (E : Type*) [NormedAddCommGroup E] [m : NormedSpace ℂ E] : NormedSpace ℂ E := m

def nested (E : Type*) [NormedAddCommGroup E] : Type _ := NormedSpace ℂ E → NormedSpace ℂ E

run_cmd LeanPrint.addView ``returned {
  kind := "template", tex := "\\operatorname{ReturnAction}(@0@;@1@)", arity := 2,
  templateArguments := some #[0, 2]
}
run_cmd LeanPrint.addView ``nested {
  kind := "template", tex := "\\operatorname{ActionMaps}(@0@)", arity := 1
}

private def contains (s part : String) : Bool := (s.splitOn part).length > 1

private partial def scopeBindings : Core.PlannedLogical → Array (Bool × String)
  | .formula _ => #[]
  | .scope _ assumptions bindings _ body _ _ =>
    bindings.map (fun b => (assumptions, b.tex)) ++ scopeBindings body
  | .assumption _ bindings premises _ body =>
    bindings.map (fun b => (true, b.tex)) ++ (premises.flatMap scopeBindings) ++ scopeBindings body
  | .letBindings _ _ body => scopeBindings body
  | .group _ _ children => children.flatMap scopeBindings

run_cmd do
  for name in #[``earlier, ``later, ``differentCarriers, ``returned, ``nested] do
    let result ← liftTermElabM <| Compiler.compileDeclaration {name, occurrenceId := name.toString}
    let declaration := result.declaration
    let bindings := scopeBindings declaration.displayBody ++
      declaration.context.map (fun b => (b.isProp, b.tex))
    for (assumption, text) in bindings do
      if assumption && contains text "NormedActions" then
        throwError "A structure collection became an anonymous hypothesis in {name}: {text}"
    if name == ``earlier || name == ``later then
      for label in ["m", "n"] do
        unless bindings.any (fun (assumption, text) => !assumption &&
            contains text (label ++ "\\in \\operatorname{NormedActions}")) do
          throwError "The actual universal introduction of {label} disappeared in {name}"
    if name == ``differentCarriers then
      unless bindings.any (fun (assumption, text) => !assumption &&
          contains text "m\\in \\operatorname{NormedActions}") &&
          bindings.any (fun (_, text) => contains text "F\\text{ is a normed vector space") do
        throwError "Expanded different-carrier scope lost the used structure or unused ambient premise"
    if name == ``returned then
      unless bindings.any (fun (assumption, text) => !assumption &&
          contains text "m\\in \\operatorname{NormedActions}") do
        throwError "A returned first-class compatible action lost its typed binder"
      let some equation := declaration.equation
        | throwError "The returned structure lost its actual defining equation"
      unless (equation.tex.replace " " "").endsWith "=m" do
        throwError "The actual returned structure was hidden by its defining notation: {equation.tex}"
    let json := result.toJson
    let .ok counts := (json.getObjVal? "coverage").bind (·.getObjVal? "counts")
      | throwError "No coverage for {name}"
    unless (counts.getObjValAs? Nat "fallback").toOption == some 0 do
      throwError "Unexpected fallback in actual role control {name}"
end CompatibleActionRoleExports
