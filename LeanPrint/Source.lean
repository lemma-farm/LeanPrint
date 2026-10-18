import LeanPrint.Registry

/-! Source capture uses Lean's command syntax and source ranges. It does not
interpret declaration bodies or replace Lean's elaborator. -/
open Lean Elab Command
namespace LeanPrint

structure SourceEntry where
  kind : String
  name : Name := .anonymous
  /-- Kernel identity for a source command without an authored declaration ID.
  Kept separate so literal reference output does not acquire a generated title. -/
  generatedName : Name := .anonymous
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
  /-- The author marked this notation as Lean syntax only. Automatic document
  inventories omit it; its exact source remains available to explicit hosts. -/
  rendersTransparently : Bool := false
  deriving Inhabited

def SourceEntry.declarationName (entry : SourceEntry) : Name :=
  if entry.generatedName.isAnonymous then entry.name else entry.generatedName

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

/-- Exact source-command lookup for hosts that allocate their own command IDs.
The shared capture includes Lean-generated names for anonymous instances. -/
def sourceEntryAt? (env : Environment) (file : String) (startByte : Nat) : Option SourceEntry :=
  (sourceEntries.getState env).find? fun entry => entry.file == file && entry.offset == startByte

def captureSource (stx : Syntax) (kind : String) (name : Name := .anonymous)
    (doc := "") (writtenAs := "") (label := "")
    (generatedName : Name := .anonymous) (rendersTransparently : Bool := false) : CommandElabM Unit := do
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
    kind, name, generatedName, module, file, source, doc, writtenAs, label, rendersTransparently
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
  let before ← getEnv
  Lean.Elab.Command.elabDeclaration stx
  let decl := stx[1]
  let kind := decl.getKind.getString!
  let named := ["abbrev", "definition", "theorem", "opaque", "axiom", "inductive",
    "coinductive", "classInductive", "structure"].contains kind
  let name := if named then (expandDeclIdCore decl[1]).1 else
    if kind == "instance" && !decl[3].isNone then
      (expandDeclIdCore decl[3][0]).1 else .anonymous
  let currNamespace ← getCurrNamespace
  let fullName := if name.isAnonymous then name else
    if `_root_ |>.isPrefixOf name then name.replacePrefix `_root_ .anonymous
    else currNamespace ++ name
  let fullName ← if name.isAnonymous then pure fullName else
    try liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdent name)
    catch _ => pure fullName
  let mut generatedName := Name.anonymous
  if kind == "instance" && name.isAnonymous then
    -- Use Lean's registered declarations, including its generated instance name.
    -- Inspect only this module and skip theorem proof tasks; never infer a name
    -- from source text or from Lean's instance-naming convention.
    let env ← getEnv
    let added := (← env.getLocalConstantInfos (skipTheoremSubDecls := true)).filter fun ci =>
      !before.contains ci.name && Meta.isInstanceCore env ci.name
    if added.size == 1 then generatedName := added[0]!.name
  -- Keep modifiers/attributes visible; only the doc comment is shown separately.
  let modifiers := stx[0]
  let doc := if modifiers[0].isNone then "" else
    (⟨modifiers[0][0]⟩ : TSyntax ``Parser.Command.docComment).getDocString
  let sourceStx := if modifiers[0].isNone then stx else
    stx.setArg 0 (modifiers.setArg 0 mkNullNode)
  captureSource sourceStx kind fullName doc (generatedName := generatedName)

end LeanPrint
