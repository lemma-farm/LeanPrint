import LeanPrint.Compiler.Document
import LeanPrint.Export

/-! Public declaration compilation for independent hosts. A host resolves Lean
names at its command/term elaboration snapshot, supplies its own occurrence
identities, and receives the same checked document/plan used by batch export.
Editor sessions, revision identities, scheduling, layout and interactions belong
to the host. Snapshots are in-process values, not a persistent wire protocol. -/
namespace LeanPrint.Compiler
open Lean Elab Term

/-- One explicit inclusion. Repeated names are allowed; occurrence identities
must be nonempty and unique within a selection. `occurrenceId` is preserved as
`Core.Declaration.selectionKey`; the planner also assigns its own structural
`occurrenceKey`. Resolve `name` using Lean's normal resolver in the host. -/
structure DeclarationRequest where
  name : Name
  occurrenceId : String
  title : Option String := none
  sectionTitle : String := ""
  newPage : Bool := false
  deriving Inhabited

/-- Reusable presentation inputs, independent of the declarations a host emits.
The environment freezes notation, profile, printer and source registries;
`vocabulary` additionally exposes these names symbolically. Hosts can capture
a document's complete vocabulary once, then render any subset or ordering. -/
structure PresentationContext where
  environment : Environment
  options : Options
  vocabulary : Array Name := #[]

def capturePresentationContextFrom (environment : Environment) (options : Options)
    (vocabulary : Array Name := #[]) : PresentationContext :=
  { environment, options, vocabulary }

def capturePresentationContext (vocabulary : Array Name := #[]) : CoreM PresentationContext := do
  return capturePresentationContextFrom (← getEnv) (← getOptions) vocabulary

/-- Captured Lean environment, options and printer/profile state. Compile this
value at a later elaboration point without reading that point's presentation
registries, declaration inventory, source spans or options. -/
structure Snapshot where
  environment : Environment
  options : Options
  title : String
  requests : Array DeclarationRequest
  entries : Array Entry
  vocabulary : Array Name := #[]

/-- Capture explicit requests from an existing command/elaboration environment.
This neither registers document entries nor changes the caller's environment. -/
def captureFrom (environment : Environment) (options : Options)
    (requests : Array DeclarationRequest) (title : String := "")
    (context : Option PresentationContext := none) : Except String Snapshot := do
  let context := context.getD (capturePresentationContextFrom environment options)
  let environment := context.environment
  let options := context.options
  let mut identities : Array String := #[]
  let mut selected := #[]
  for request in requests do
    if request.occurrenceId.isEmpty || identities.contains request.occurrenceId then
      throw s!"Duplicate or empty host occurrence identity: {request.occurrenceId}"
    identities := identities.push request.occurrenceId
    let some ci := environment.find? request.name
      | throw s!"Unknown Lean declaration: {request.name}"
    unless isStructure environment request.name || (ci matches .defnInfo _ | .thmInfo _) do
      throw s!"Expected definition, structure, or theorem: {request.name}"
    let heading := request.title.getD <|
      (texDecl.getParam? environment request.name).map (·.title) |>.getD request.name.getString!
    selected := selected.push <| captureEntry environment request.name heading
      request.sectionTitle request.newPage
  return { environment, options, title, requests, entries := selected, vocabulary := context.vocabulary }

def capture (requests : Array DeclarationRequest) (title : String := "")
    (context : Option PresentationContext := none) : CoreM Snapshot := do
  match captureFrom (← getEnv) (← getOptions) requests title context with
  | .ok snapshot => return snapshot
  | .error message => throwError "Cannot capture declaration selection: {message}"

/-- Extract a typed source document before validation and planning. Call
`compileDocument` on the result to obtain the checked shared presentation plan.
The old printer/bridge is reused,
but document registration, filenames and whole-document selection are not part
of the public declaration API. Selected blocks are flat and in request order;
section metadata remains on each declaration for document hosts to arrange. -/
def extractDocument (snapshot : Snapshot) : TermElabM Core.Document := do
  let legacy ← withEnv snapshot.environment <| withOptions (fun _ => snapshot.options) <|
    prettySelectedDocument snapshot.title snapshot.entries snapshot.vocabulary
  let document ← match profileit "LeanPrint.legacyBridge" (← getOptions) (fun _ => Bridge.Legacy.document legacy) with
    | .ok document => pure document
    | .error message => throwError "Cannot extract declaration selection: {message}"
  let declarations := document.blocks.flatMap fun block => Id.run do
    let rec collect : Core.Block → Array Core.Declaration
      | .declaration declaration => #[declaration]
      | .section _ _ _ children | .inclusion _ children => children.flatMap collect
      | _ => #[]
    return collect block
  unless declarations.size == snapshot.requests.size do
    throwError "Declaration extraction changed the explicit selection inventory"
  let mut blocks := #[]
  let mut selections := #[]
  for declaration in declarations, request in snapshot.requests do
    unless declaration.id == request.name.toString do
      throwError "Declaration extraction changed requested name {request.name}"
    let title := if request.title.isNone && declaration.relationship.isSome then
      "Underlying structure" else declaration.title
    blocks := blocks.push <| .declaration { declaration with selectionKey := request.occurrenceId, title }
    selections := selections.push {
      key := request.occurrenceId, declarationId := some declaration.id : Core.Selection }
  return { document with blocks, selections := some selections }

/-- Compile a captured selection in-process. Lean printer/elaboration failures
use ordinary Lean errors. Typed document and plan validation is the same path
as batch export. The caller retains ownership of its elaboration/session state. -/
def compile (snapshot : Snapshot) (policy : Core.Policy := {}) : TermElabM Compilation := do
  match compileDocument (← extractDocument snapshot) policy with
  | .ok result => return result
  | .error message => throwError "Cannot compile declaration selection: {message}"

/-- Capture and compile exactly these requests at the current elaboration point. -/
def compileDeclarations (requests : Array DeclarationRequest) (title : String := "")
    (policy : Core.Policy := {}) (context : Option PresentationContext := none) :
    TermElabM Compilation := do
  compile (← capture requests title context) policy

structure DeclarationCompilation where
  compilation : Compilation
  declaration : Core.PlannedDeclaration

/-- Canonical selected-document plan containing one top-level declaration block,
suitable for `mountDeclaration` in an independently hosted browser component. -/
def DeclarationCompilation.toJson (result : DeclarationCompilation) : Json :=
  result.compilation.toJson

instance : ToJson DeclarationCompilation := ⟨DeclarationCompilation.toJson⟩

def compileDeclaration (request : DeclarationRequest) (policy : Core.Policy := {})
    (context : Option PresentationContext := none) : TermElabM DeclarationCompilation := do
  let compilation ← compileDeclarations #[request] (policy := policy) (context := context)
  let some declaration := compilation.declaration? request.occurrenceId
    | throwError "Compiled declaration occurrence is missing: {request.occurrenceId}"
  return { compilation, declaration }

/-- Compile a captured source command. Verified parent coercions get a
mathematical presentation; unsupported instances and non-declaration commands
retain the literal reference presentation. Hosts retain their own occurrence
IDs and can find generated instance names through `sourceEntryAt?`.
This entry point does not register document selections or mutate an environment. -/
def compileSourceEntry (entry : SourceEntry) (occurrenceId : String)
    (title : Option String := none) (policy : Core.Policy := {})
    (context : Option PresentationContext := none) : TermElabM DeclarationCompilation := do
  if occurrenceId.isEmpty then throwError "Empty host occurrence identity"
  let context ← match context with
    | some context => pure context
    | none => capturePresentationContext
  withEnv context.environment <| withOptions (fun _ => context.options) do
    let name := entry.declarationName
    let recognized ← if entry.kind == "instance" then
        withProjectionCoercion? name (fun _ => pure ())
      else pure none
    let pretty := if entry.kind == "instance" then recognized.isSome else
      !entry.name.isAnonymous && ((context.environment.find? entry.name).any
        fun ci => isStructure context.environment entry.name || (ci matches .defnInfo _ | .thmInfo _))
    if pretty then
      return ← compileDeclaration { name, occurrenceId, title }
        policy (some context)
    let macros := (views.getState (← getEnv)).toList.filterMap fun (name, view) =>
      if view.kind == "htmlMacro" then some (name.getString!, str view.tex) else none
    let legacy := obj [("schema", toJson (1 : Nat)), ("mode", str "reference"),
      ("title", str ""), ("htmlMacros", obj macros),
      ("declarations", toJson #[← referenceEntry entry])]
    let document : Core.Document ← ofExcept <| Bridge.Legacy.referenceDocument legacy
    let some (Core.Block.declaration declaration) := document.blocks[0]?
      | throwError "Missing reference declaration"
    let declaration := { declaration with
      id := if name.isAnonymous then occurrenceId else name.toString
      selectionKey := occurrenceId
      title := title.getD (if entry.kind == "instance" && entry.name.isAnonymous then
        "Lean instance" else declaration.title) }
    let compilation ← ofExcept <| compileDocument { document with
      blocks := #[.declaration declaration]
      selections := some #[{key := occurrenceId, declarationId := some declaration.id}] } policy
    let some declaration := compilation.declaration? occurrenceId
      | throwError "Missing source occurrence"
    return {compilation, declaration}

end LeanPrint.Compiler
