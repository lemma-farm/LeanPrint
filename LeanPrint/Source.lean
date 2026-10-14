import LeanPrint.Registry

/-! Source capture uses Lean's command syntax and source ranges. It does not
interpret declaration bodies or replace Lean's elaborator. -/
open Lean Elab Command
namespace LeanPrint

/-- Preserve explicit source annotations without changing their elaboration or
kernel meaning. Inferred types and inserted coercions carry no marker. -/
@[term_elab Lean.Parser.Term.typeAscription]
def elabPresentedType : Term.TermElab := fun stx expected => do
  let e ← Term.elabTypeAscription stx expected
  -- Mathlib macros also insert type-ascription syntax to guide elaboration.
  -- Only a canonical source range proves that the author wrote this one.
  if (stx.getRange? (canonicalOnly := true)).isNone then return e
  match stx with
  | `(($_term : $_type)) =>
    return mkMData (KVMap.empty.setBool `LeanPrint.explicitType true) e
  | _ => return e

@[term_elab coeNotation]
def elabPresentedCoe : Term.TermElab := fun stx expected => do
  let e ← Term.elabCoe stx expected
  if (stx.getRange? (canonicalOnly := true)).isSome then
    return mkMData (KVMap.empty.setBool `LeanPrint.explicitType true) e
  return e

structure SourceEntry where
  kind : String
  name : Name := .anonymous
  module : String
  file : String
  source : String
  line : Nat
  endLine : Nat
  offset : Nat
  endOffset : Nat
  doc : String := ""
  writtenAs : String := ""
  label : String := ""
  deriving Inhabited

initialize sourceEntries : SimplePersistentEnvExtension SourceEntry (Array SourceEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.sourceEntries
    addEntryFn := Array.push
    -- Reference documents describe the current module, not all its imports.
    addImportedFn := fun _ => #[]
  }

/-- Imported authored spans are available to explicit `#render` selections.
`sourceEntries` above stays local so reference export does not absorb imports. -/
initialize authoredSpans : SimplePersistentEnvExtension SourceEntry (Array SourceEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.authoredSpans
    addEntryFn := Array.push
    addImportedFn := fun arrays => arrays.foldl (· ++ ·) #[]
  }

def captureSource (stx : Syntax) (kind : String) (name : Name := .anonymous)
    (doc := "") (writtenAs := "") (label := "") : CommandElabM Unit := do
  -- Lean expands infix/prefix/postfix into notation before elaboration. Recover
  -- the author's command from the native expansion stack, not synthetic tokens.
  let stx := (← read).macroStack.foldl (fun current expansion =>
    if (kind == "notation" && expansion.before.isOfKind ``Parser.Command.mixfix) ||
        expansion.before.isOfKind `LeanPrint.unpackDeclaration then
      expansion.before
    else current) stx
  let label := if stx.isOfKind ``Parser.Command.mixfix then
    (stx.getArgs.findSome? (·.isStrLit?)).map (·.trimAscii.toString) |>.getD label
    else label
  let some range := stx.getRange? (canonicalOnly := true) | return
  let map ← getFileMap
  let source := String.Pos.Raw.extract map.source range.start range.stop
  let file ← getFileName
  let module := (← getEnv).mainModule.toString
  let entry : SourceEntry := {
    kind, name, module, file, source, doc, writtenAs, label
    line := (map.toPosition range.start).line
    endLine := (map.toPosition range.stop).line
    offset := range.start.byteIdx
    endOffset := range.stop.byteIdx
  }
  modifyEnv fun env => authoredSpans.addEntry (sourceEntries.addEntry env entry) entry

/-- Capture the original declaration (including all fields and its proof) after
the ordinary elaborator has accepted it. Anonymous instances retain their source. -/
@[command_elab Lean.Parser.Command.declaration]
def elabSourceDeclaration : CommandElab := fun stx => do
  Lean.Elab.Command.elabDeclaration stx
  let decl := stx[1]
  let kind := decl.getKind.getString!
  let named := ["abbrev", "definition", "theorem", "opaque", "axiom", "inductive",
    "coinductive", "classInductive", "structure"].contains kind
  let name := if named then (expandDeclIdCore decl[1]).1 else .anonymous
  let currNamespace ← getCurrNamespace
  let fullName := if name.isAnonymous then name else
    if `_root_ |>.isPrefixOf name then name.replacePrefix `_root_ .anonymous
    else currNamespace ++ name
  let fullName ← if name.isAnonymous then pure fullName else
    try liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdent name)
    catch _ => pure fullName
  -- Keep modifiers/attributes visible; only the doc comment is shown separately.
  let modifiers := stx[0]
  let doc := if modifiers[0].isNone then "" else
    (⟨modifiers[0][0]⟩ : TSyntax ``Parser.Command.docComment).getDocString
  let sourceStx := if modifiers[0].isNone then stx else
    stx.setArg 0 (modifiers.setArg 0 mkNullNode)
  captureSource sourceStx kind fullName doc

end LeanPrint
