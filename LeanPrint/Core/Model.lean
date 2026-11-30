import Lean

/-! Typed, output-independent presentation data. No mathematical library,
document genre, transport, or renderer is a dependency of this module. -/
namespace LeanPrint.Core
open Lean

abbrev BinderId := String

/-- Exact UTF-8 source bytes. Pretty-printer output must never inhabit this type. -/
structure SourceSpan where
  file : String
  startByte : Nat
  endByte : Nat
  text : String
  deriving Inhabited, ToJson, FromJson

inductive Origin where
  | unknown
  | literal (span : SourceSpan)
  | elaborated (declaration : String) (pretty : String)
  | derived (rule : String) (sources : Array String)
  | legacy (description : String)
  deriving Inhabited, ToJson, FromJson

/-- Existing navigation identity assigned by the expression printer. This is
not a local binder identity and must not be inferred from visible TeX. -/
structure NavigationTarget where
  id : String
  declaration : Option String := none
  bindingId : Option BinderId := none
  occurrence : Option Nat := none
  deriving Inhabited, ToJson, FromJson

inductive MathFragment where
  | text (tex : String)
  /-- Generated Lean snippet with safe compositional mathematical typography. -/
  | fallback (tex : String) (generatedLean : String)
  | reference (target : NavigationTarget) (children : Array MathFragment)
  /-- A nested expression boundary that must not inherit its parent's hover target. -/
  | group (children : Array MathFragment)
  deriving Inhabited

partial def MathFragment.plainTex : MathFragment → String
  | .text tex | .fallback tex _ => tex
  | .reference _ children => String.join (children.toList.map MathFragment.plainTex)
  | .group children => String.join (children.toList.map MathFragment.plainTex)

partial def MathFragment.toJson : MathFragment → Json
  | .fallback tex generatedLean => Json.mkObj [("kind", Lean.toJson "fallback"),
      ("tex", Lean.toJson tex), ("generatedLean", Lean.toJson generatedLean)]
  | .text tex => Json.mkObj [("kind", Lean.toJson "text"), ("tex", Lean.toJson tex)]
  | .reference target children => Json.mkObj [("kind", Lean.toJson "reference"),
      ("target", Lean.toJson target), ("children", Json.arr (children.map MathFragment.toJson))]
  | .group children => Json.mkObj [("kind", Lean.toJson "group"),
      ("children", Json.arr (children.map MathFragment.toJson))]

partial def MathFragment.fromJson (json : Json) : Except String MathFragment := do
  match ← json.getObjValAs? String "kind" with
  | "fallback" => return .fallback (← json.getObjValAs? String "tex") (← json.getObjValAs? String "generatedLean")
  | "text" => return .text (← json.getObjValAs? String "tex")
  | "reference" =>
    let target ← json.getObjValAs? NavigationTarget "target"
    let children ← (← (← json.getObjVal? "children").getArr?).mapM MathFragment.fromJson
    return .reference target children
  | "group" => return .group (← (← (← json.getObjVal? "children").getArr?).mapM MathFragment.fromJson)
  | kind => throw s!"Unknown mathematical fragment kind: {kind}"

instance : ToJson MathFragment := ⟨MathFragment.toJson⟩
instance : FromJson MathFragment := ⟨MathFragment.fromJson⟩

/-- A complete formula operand. Kept separate so a mathematical left side and
a generated Lean fallback right side can coexist without mixing their languages. -/
structure FormulaPart where
  tex : String
  leanFallback : Option String := none
  fragments : Array MathFragment := #[]
  deriving Inhabited, ToJson, FromJson

structure EquationParts where
  lhs : FormulaPart
  rhs : FormulaPart
  deriving Inhabited, ToJson, FromJson

/-- A rendered mathematical leaf, with independently retained evidence.
`leanFallback` is generated Lean display, never literal author source. -/
structure Formula where
  tex : String
  leanFallback : Option String := none
  fragments : Array MathFragment := #[]
  equation : Option EquationParts := none
  provenance : Origin := .unknown
  references : Array BinderId := #[]
  display : Bool := false
  source : Option SourceSpan := none
  evidence : Option Json := none
  deriving Inhabited, ToJson, FromJson

inductive BindingKind where
  | variable | hypothesis | instance
  deriving Inhabited, BEq, ToJson, FromJson

structure Binding where
  id : BinderId
  name : String
  display : Formula
  type : Formula
  kind : BindingKind := .variable
  value : Option Formula := none
  /-- IDs/evidence folded into this presentation, in original dependency order. -/
  sources : Array Json := #[]
  deriving Inhabited, ToJson, FromJson

inductive ScopeKind where
  | universal | existential | comprehension | assumption | custom
  deriving Inhabited, BEq, ToJson, FromJson

structure ScopeHeader where
  kind : ScopeKind
  /-- Explicit domain wording overrides the default language policy. -/
  label : String := ""
  continuation : String := ""
  /-- False when an upstream presentation already chose complete continuation wording. -/
  inferContinuation : Bool := true
  deriving Inhabited, ToJson, FromJson

inductive GroupRole where
  | sequence | alternatives | equivalence
  deriving Inhabited, BEq, ToJson, FromJson

inductive Logical where
  | formula (value : Formula)
  | scope (header : ScopeHeader) (bindings : Array Binding) (body : Logical)
  /-- Canonical premise trees stay inside the implication boundary. One per binding. -/
  | assumption (header : ScopeHeader) (bindings : Array Binding)
      (premises : Array Logical) (body : Logical)
  | letBindings (bindings : Array Binding) (body : Logical)
  | group (role : GroupRole) (label : String) (children : Array Logical)
  deriving Inhabited, ToJson, FromJson

structure Field where
  id : String
  /-- Local identity in the record telescope, distinct from the projection name. -/
  binderId : Option BinderId := none
  name : String
  doc : String := ""
  isProp : Bool := false
  binding : Formula
  type : Logical
  parent : Bool := false
  sources : Array String := #[]
  deriving Inhabited, ToJson, FromJson

structure Parent where
  name : String
  type : Formula
  components : Option Formula := none
  /-- Authored alias for the actual inherited constructor-field receiver. -/
  receiver : Option Formula := none
  fields : Array Field := #[]
  deriving Inhabited, FromJson

/-- Optional receiver aliases first appeared in contract 6. Omitting an absent
alias preserves the exact evidence shape of earlier contracts. -/
def Parent.toJson (parent : Parent) : Json := Json.mkObj ([
  ("name", Lean.toJson parent.name), ("type", Lean.toJson parent.type),
  ("components", Lean.toJson parent.components), ("fields", Lean.toJson parent.fields)] ++
  parent.receiver.toList.map (fun receiver => ("receiver", Lean.toJson receiver)))

instance : ToJson Parent := ⟨Parent.toJson⟩

inductive DeclarationKind where
  | theorem | definition | structure | «inductive» | literal
  deriving Inhabited, BEq, ToJson, FromJson

structure Definition where
  lhs : Formula
  body : Logical
  presentation : Option Logical := none
  isProp : Bool := false
  resultType : Option Formula := none
  deriving Inhabited, ToJson, FromJson

/-- Compiler-verified direct parent projection installed as a Lean coercion.
The declaration's original definition and literal source remain separate evidence.
This records a map, without asserting injectivity or a set inclusion. -/
structure ProjectionRelationship where
  family : String
  owner : String
  parent : String
  projection : String
  sourceType : Formula
  targetType : Formula
  map : Formula
  deriving Inhabited, ToJson, FromJson

structure SourceOwner where
  moduleName : String
  declaration : Option String := none
  file : Option String := none
  deriving Inhabited, ToJson, FromJson

/-- Absence of evidence does not establish why source is unavailable. -/
inductive SourceAbsence where
  | unknown (reason : String)
  | unavailable (reason : String)
  deriving Inhabited, ToJson, FromJson

structure Declaration where
  id : String
  /-- Selection identity is independent of declaration and display occurrence. -/
  selectionKey : String := ""
  /-- Presentation identity for source entries without a declaration name. -/
  nodeKey : String := ""
  title : String
  kind : DeclarationKind
  sourceKind : String := ""
  inductiveRecursive : Bool := false
  «section» : String := ""
  doc : String := ""
  leanType : String := ""
  hasSorry : Bool := false
  newPage : Bool := false
  /-- Declaration-local macro environment; never merge scoped overrides globally. -/
  htmlMacros : Json := Json.mkObj []
  context : Array Binding := #[]
  body : Logical
  /-- Opts into a notation row when present. A definition's row uses
  `Definition.lhs`; a distinct signature remains evidence. Absence never hides
  the declaration's mathematical body. -/
  signature : Option Formula := none
  definition : Option Definition := none
  relationship : Option ProjectionRelationship := none
  parents : Array Parent := #[]
  fields : Array Field := #[]
  /-- Grouped fields are display alternatives; original fields stay above. -/
  fieldPresentation : Array Field := #[]
  source : Option SourceSpan := none
  owner : Option SourceOwner := none
  sourceAbsence : SourceAbsence := .unknown "Source availability was not recorded"
  writtenAs : Option Formula := none
  evidence : Option Json := none
  deriving Inhabited, ToJson, FromJson

/-- Older saved declarations predate the optional inductive recursion metadata. -/
private def declarationFromJsonCurrent : Json → Except String Declaration :=
  (inferInstance : FromJson Declaration).fromJson?

instance (priority := high) : FromJson Declaration where
  fromJson? json := declarationFromJsonCurrent <|
    if !(json.getObjVal? "inductiveRecursive").isOk then
      json.setObjVal! "inductiveRecursive" (toJson false)
    else json

/-- Ordered document structure. Inclusions retain their identity and content. -/
inductive Block where
  | declaration (value : Declaration)
  | paragraph (text : String)
  | formula (value : Formula)
  | literal (source : SourceSpan)
  | section (id title : String) (level : Nat) (children : Array Block)
  /-- Editorial grouping of complete declarations. Its heading makes no
  assertion about the mathematical relation between its members. -/
  | editorialGroup (id title note : String) (children : Array Block)
  | inclusion (id : String) (children : Array Block)
  deriving Inhabited, ToJson, FromJson

structure Assets where
  texPreamble : String := ""
  htmlMacros : Json := Json.mkObj []
  glyphs : Json := Json.mkObj []
  deriving Inhabited, ToJson, FromJson

inductive SelectionDisposition where
  | render | unavailable | omitted
  deriving Inhabited, BEq, ToJson, FromJson

/-- Intent captured before rendering. Unavailable/omitted selections require an
explicit reason; missing declarations cannot silently disappear from accounting. -/
structure Selection where
  key : String
  declarationId : Option String := none
  disposition : SelectionDisposition := .render
  reason : Option String := none
  deriving Inhabited, BEq, ToJson, FromJson

inductive DiagnosticSeverity where
  | information | warning | error
  deriving Inhabited, BEq, ToJson, FromJson

structure Diagnostic where
  severity : DiagnosticSeverity
  code : String
  message : String
  selectionKey : Option String := none
  occurrenceKey : Option String := none
  deriving Inhabited, ToJson, FromJson

structure Document where
  title : String
  assets : Assets := {}
  blocks : Array Block
  /-- `none` means the input did not record a complete selection inventory. -/
  selections : Option (Array Selection) := none
  diagnostics : Array Diagnostic := #[]
  deriving Inhabited, ToJson, FromJson

end LeanPrint.Core
