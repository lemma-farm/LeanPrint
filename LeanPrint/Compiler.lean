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
  /-- Whole-document global annotations, when the host is compiling a document.
  Local notation and printer state still come from the captured environment. -/
  documentContext : Option DocumentPresentationContext := none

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
  documentContext : Option DocumentPresentationContext := none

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
  return {
    environment, options, title, requests
    entries := selected
    vocabulary := context.vocabulary
    documentContext := context.documentContext }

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
    prettySelectedDocument snapshot.title snapshot.entries snapshot.vocabulary snapshot.documentContext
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
      "Coercions" else declaration.title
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

/-- Compile a fully elaborated proposition in the caller's current local context.
This is presentation data, not evidence that the proposition has been proved.
Only its transitive local dependencies are included. No kernel declaration or
selection registration is added; source absence is explicit. The current Lean
environment and options supply the same scoped vocabulary as declaration compilation. -/
def compileProposition (proposition : Expr) (occurrenceId : String)
    (policy : Core.Policy := {}) : TermElabM DeclarationCompilation := do
  if occurrenceId.isEmpty then throwError "Empty host occurrence identity"
  let proposition ← instantiateMVars proposition
  unless ← Meta.isProp proposition do throwError "Expected a proposition"
  if proposition.hasExprMVar || proposition.hasLooseBVars || proposition.hasSorry then
    throwError "Proposition must be fully elaborated and contain no sorry"
  let locals := (← getLCtx).foldl (fun result decl => result.push decl) #[]
  let mut needed := (Lean.collectFVars {} proposition).fvarIds
  for decl in locals.reverse do
    if needed.contains decl.fvarId then
      let type ← instantiateMVars decl.type
      let value? ← decl.value?.mapM instantiateMVars
      if type.hasExprMVar || type.hasLooseBVars || type.hasSorry ||
          value?.any (fun value => value.hasExprMVar || value.hasLooseBVars || value.hasSorry) then
        throwError "Proposition context must be fully elaborated and contain no sorry"
      let dependencies := (Lean.collectFVars {} type).fvarIds ++
        (value?.map (fun value => (Lean.collectFVars {} value).fvarIds)).getD #[]
      for dependency in dependencies do
        if !needed.contains dependency then needed := needed.push dependency
  let (expression, parameters) ←
      ((do
        let expression ← LeanPrint.expression proposition
        let parameters ← (locals.filter fun decl => needed.contains decl.fvarId).mapM fun decl => do
          let parameter ← LeanPrint.parameter (mkFVar decl.fvarId)
          if let some value := decl.value? then
            unless ← Meta.isProp decl.type do
              return parameter.setObjVal! "value" (← LeanPrint.expression value)
          return parameter
        return (expression, parameters) : LeanTeX.LatexPrinterM (Json × Array Json)).run
          {familySubscripts := false, allowShadowing := false}).run' {}
  let expression := expression.setObjVal! "logical" (LeanPrint.Document.logicalTree expression)
  let item ← ofExcept <| Bridge.Legacy.openProposition expression parameters occurrenceId
  -- Obtain active assets through the same path as selected declarations.
  let base ← ofExcept <| Bridge.Legacy.document (← prettySelectedDocument "" #[])
  let compilation ← ofExcept <| compileDocument { base with
    blocks := #[.declaration item]
    selections := some #[{key := occurrenceId, declarationId := some occurrenceId}] } policy
  let some declaration := compilation.declaration? occurrenceId
    | throwError "Compiled proposition occurrence is missing: {occurrenceId}"
  return {compilation, declaration}

private def compileLiteralSourceEntry (entry : SourceEntry) (occurrenceId : String)
    (title : Option String) (policy : Core.Policy) (reason : Option String := none) :
    TermElabM DeclarationCompilation := do
  let name := entry.declarationName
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
  let diagnostics := reason.toArray.map fun message => {
    severity := .warning, code := "literal-fallback", message,
    selectionKey := some occurrenceId : Core.Diagnostic }
  let compilation ← ofExcept <| compileDocument { document with
    blocks := #[.declaration declaration], diagnostics
    selections := some #[{key := occurrenceId, declarationId := some declaration.id}] } policy
  let some declaration := compilation.declaration? occurrenceId
    | throwError "Missing source occurrence"
  return {compilation, declaration}

/-- Compile a captured source command. Verified parent coercions get a
mathematical presentation; unsupported instances and failed presentations retain
literal source. Presentation failures are recorded as diagnostics in the plan.
This entry point does not register document selections or mutate an environment. -/
def compileSourceEntry (entry : SourceEntry) (occurrenceId : String)
    (title : Option String := none) (policy : Core.Policy := {})
    (context : Option PresentationContext := none) : TermElabM DeclarationCompilation := do
  if occurrenceId.isEmpty then throwError "Empty host occurrence identity"
  let context ← context.getDM capturePresentationContext
  withEnv context.environment <| withOptions (fun _ => context.options) do
    let name := entry.declarationName
    let recognized ← if entry.kind == "instance" then
        withProjectionCoercion? name (fun _ => pure ())
      else pure none
    let pretty := if entry.kind == "instance" then recognized.isSome else
      !entry.name.isAnonymous && ((context.environment.find? entry.name).any
        fun ci => isStructure context.environment entry.name || (ci matches .defnInfo _ | .thmInfo _))
    if pretty then
      try
        return ← compileDeclaration { name, occurrenceId, title } policy (some context)
      catch error =>
        return ← compileLiteralSourceEntry entry occurrenceId title policy
          (some s!"{name}: {← error.toMessageData.toString}")
    compileLiteralSourceEntry entry occurrenceId title policy

/-- Compile a complete source document from presentation contexts captured after
successive commands. Contexts contain no frontend or editor state. Explicit
curation preserves its authored selection; ordinary modules include every local
source declaration. Import-only wrappers retain their imported document stream.
Each source is compiled in its own context, including local notation/options. -/
def compileSourceDocument (contexts : Array PresentationContext) (title : String)
    (policy : Core.Policy := {}) : Command.CommandElabM Compilation := do
  let some finalContext := contexts.back?
    | throwError "A source document requires at least one captured context"
  let env := finalContext.environment
  if curatedDocument.getState env || (sourceEntries.getState env).isEmpty then
    let legacy ← withEnv env <| Command.withScope (fun scope => {scope with opts := finalContext.options}) <|
      prettyDocument title
    return ← ofExcept <| compileLegacyDocument legacy policy
  let explicit := (localEntries.getState env).map (·.name)
  -- Inspect every captured scope, including registrations added after a definition.
  let callbacks := contexts.foldl (fun names context =>
    (presentationCallbackDeclarations context.environment).foldl
      (fun names name => names.insert name) names) ({} : NameSet)
  let mut items : Array (PresentationContext × Sum SourceEntry DocumentItem) := #[]
  let mut sourceCount := 0
  let mut itemCount := 0
  for context in contexts do
    let authored := localDocumentItems.getState context.environment
    items := items ++ (authored.extract itemCount authored.size).map (context, .inr ·)
    itemCount := authored.size
    let sources := sourceEntries.getState context.environment
    for source in sources.extract sourceCount sources.size do
      if source.kind == "notation" && source.rendersTransparently then continue
      unless explicit.contains source.declarationName || callbacks.contains source.declarationName do
        items := items.push (context, .inl source)
    sourceCount := sources.size
  let vocabulary := items.filterMap fun (_, item) => match item with
    | .inl source => if source.declarationName.isAnonymous then none else some source.declarationName
    | .inr (.inl entry) => some entry.name
    | .inr (.inr _) => none
  Command.liftTermElabM do
    let documentContext := some (captureDocumentPresentationContext env)
    let base ← withEnv env <| prettySelectedDocument title #[] vocabulary
      documentContext
    let mut document ← ofExcept <| Bridge.Legacy.document base
    let mut blocks := document.blocks
    let mut selections := #[]
    let mut sectionTitle := ""
    let mut sectionBlocks := #[]
    for (context, item) in items, index in [:items.size] do
      let itemSection ← match item with
        | .inl _ => withEnv context.environment <| withOptions (fun _ => context.options) do
            return ((← sectionHeading).getD (heading.getState context.environment)).1
        | .inr (.inl entry) => pure entry.sectionTitle
        | .inr (.inr note) => pure note.sectionTitle
      if itemSection != sectionTitle && !sectionBlocks.isEmpty then
        blocks := if sectionTitle.isEmpty then blocks ++ sectionBlocks else
          blocks.push (.section s!"source-section-{index}" sectionTitle 1 sectionBlocks)
        sectionBlocks := #[]
      sectionTitle := itemSection
      if let .inr (.inr note) := item then
        sectionBlocks := sectionBlocks.push (.paragraph note.text)
        continue
      let key := s!"source/{index}"
      let extracted : Core.Document ← match item with
        | .inl source => do
          let result ← compileSourceEntry source key (policy := policy)
            (context := some { context with vocabulary, documentContext })
          pure result.compilation.document
        | .inr (.inl entry) => do
          let snapshot : Snapshot := {
            environment := env
            options := context.options
            title
            requests := #[{name := entry.name, occurrenceId := key, title := some entry.title}]
            entries := #[entry]
            documentContext
            vocabulary }
          try extractDocument snapshot
          catch error =>
            let some source := (authoredSpans.getState env).find? (·.declarationName == entry.name)
              | throw error
            let result ← withEnv env <| compileLiteralSourceEntry source key (some entry.title) policy
              (some s!"{entry.name}: {← error.toMessageData.toString}")
            pure result.compilation.document
        | .inr (.inr _) => unreachable!
      let some (Core.Block.declaration declaration) := extracted.blocks[0]?
        | throwError "Source occurrence {key} produced no declaration"
      sectionBlocks := sectionBlocks.push (.declaration declaration)
      selections := selections.push {key, declarationId := some declaration.id : Core.Selection}
      document := { document with diagnostics := document.diagnostics ++ extracted.diagnostics }
    blocks := if sectionTitle.isEmpty then blocks ++ sectionBlocks else
      blocks.push (.section "source-section-last" sectionTitle 1 sectionBlocks)
    ofExcept <| compileDocument { document with blocks, selections := some selections } policy

end LeanPrint.Compiler
