import LeanPrint.Core.Plan
import Verso.Doc

/-! Genre-independent projection into Verso's built-in math and source nodes.
This projection needs no extension registration, so it can be used with any genre.
The original `Formula` remains the authoritative source for provenance and binding IDs;
the built-in Verso math node stores TeX only. -/

namespace LeanPrintVerso.Generic

open LeanPrint.Core

inductive PartView where
  | math (tex : String)
  | fallback (lean : String)

inductive FormulaView where
  | single (part : PartView)
  | splitEquation (lhs rhs : PartView)

def partView (tex : String) (fallback : Option String) : PartView :=
  match fallback with
  | some lean => .fallback lean
  | none => if tex.isEmpty then .fallback "[math unavailable]" else .math tex

/-- A mixed equation needs separate renderers for its TeX and Lean sides. -/
def formulaView (f : Formula) : FormulaView :=
  match f.equation with
  | some eqn =>
    if eqn.lhs.leanFallback.isSome || eqn.rhs.leanFallback.isSome ||
       eqn.lhs.tex.isEmpty || eqn.rhs.tex.isEmpty then
      .splitEquation
        (partView eqn.lhs.tex eqn.lhs.leanFallback)
        (partView eqn.rhs.tex eqn.rhs.leanFallback)
    else .single (partView f.tex f.leanFallback)
  | none => .single (partView f.tex f.leanFallback)

private def partInline {g : _root_.Verso.Doc.Genre}
    (mode : Lean.Doc.MathMode) : PartView → _root_.Verso.Doc.Inline g
  | .math tex => .math mode tex
  | .fallback lean => .code lean

def formulaInline {g : _root_.Verso.Doc.Genre} (f : Formula) : _root_.Verso.Doc.Inline g :=
  match formulaView f with
  | .single part => partInline (if f.display then .display else .inline) part
  | .splitEquation lhs rhs =>
    .concat #[partInline .inline lhs, .text " := ", partInline .inline rhs]

def formulaBlock {g : _root_.Verso.Doc.Genre} (f : Formula) : _root_.Verso.Doc.Block g :=
  .para #[formulaInline f]

def literalInline {g : _root_.Verso.Doc.Genre} (src : SourceSpan) : _root_.Verso.Doc.Inline g :=
  .code src.text

def paragraph {g : _root_.Verso.Doc.Genre} (s : String) : _root_.Verso.Doc.Block g :=
  .para #[.text s]

end LeanPrintVerso.Generic

namespace LeanPrintVerso.Generic

open LeanPrint.Core

private abbrev VBlock (g : _root_.Verso.Doc.Genre) := _root_.Verso.Doc.Block g
private abbrev VInline (g : _root_.Verso.Doc.Genre) := _root_.Verso.Doc.Inline g

private def bindingBlock {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (b : PlannedBinding) : VBlock g :=
  .para #[mkInline b.formula]

/-- All labels and joins here come from the core plan. This is a structural
projection only; it does not inspect Lean expressions or infer mathematics. -/
partial def logicalBlocksWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g) :
    PlannedLogical → Array (VBlock g)
  | .formula f => #[mkBlock f]
  | .scope label _ bindings continuation body _ _ =>
      let suffix := match body with | .group .sequence .. => ":" | _ => ""
      (if label.isEmpty then #[] else #[paragraph label]) ++
      bindings.map (bindingBlock mkInline) ++
      (if continuation.isEmpty then #[] else #[paragraph (continuation ++ suffix)]) ++
      logicalBlocksWith mkInline mkBlock body
  | .assumption label _bindings premises continuation body =>
      (if label.isEmpty then #[] else #[paragraph label]) ++
      premises.flatMap (logicalBlocksWith mkInline mkBlock) ++
      (if continuation.isEmpty then #[] else #[paragraph continuation]) ++
      logicalBlocksWith mkInline mkBlock body
  | .letBindings label bindings body =>
      (if label.isEmpty then #[] else #[paragraph label]) ++
      bindings.map (bindingBlock mkInline) ++
      logicalBlocksWith mkInline mkBlock body
  | .group .sequence label children =>
      (if label.isEmpty then #[] else #[paragraph label]) ++
      children.flatMap (logicalBlocksWith mkInline mkBlock)
  | .group .alternatives label children =>
      #[paragraph (if label.isEmpty then "Alternatives" else label),
        .ol 1 (children.map fun child =>
          Lean.Doc.ListItem.mk (logicalBlocksWith mkInline mkBlock child))]
  | .group .equivalence label children =>
      #[paragraph (if label.isEmpty then "Equivalent statements" else label)] ++
      ((children.mapIdx fun i child =>
        (if i == 0 then #[] else #[paragraph "⇔"]) ++
        logicalBlocksWith mkInline mkBlock child).foldl (· ++ ·) #[])

private def declarationContentsWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (d : PlannedDeclaration) : Array (VBlock g) := Id.run do
  let mut out : Array (VBlock g) := #[]
  if !d.original.doc.isEmpty then out := out.push (paragraph d.original.doc)
  if let some signature := d.introduction.signature then
    out := out.push (mkBlock signature)
  for row in d.contextRows do
    if !row.label.isEmpty then out := out.push (paragraph row.label)
    out := out ++ row.bindings.map (bindingBlock mkInline)
  if let some lead := d.introduction.lead then out := out.push (mkBlock lead)
  if !d.introduction.label.isEmpty then out := out.push (paragraph d.introduction.label)
  if d.original.kind != .structure && d.original.kind != .«inductive» then
    out := out ++ logicalBlocksWith mkInline mkBlock d.displayBody
  let fieldBlocks (field : PlannedField) : Array (VBlock g) :=
    let caption := field.presentation.caption
    let description := field.presentation.description
    let introduction := if caption.isEmpty then description else
      caption ++ (if description.isEmpty then "" else ": " ++ description)
    (if introduction.isEmpty then #[] else #[paragraph introduction]) ++
      logicalBlocksWith mkInline mkBlock field.body
  for parent in d.parents do
    out := out.push (.para (#[.text "Extends ", mkInline parent.original.type] ++
      (match parent.original.receiver with
      | some receiver => #[.text " as ", mkInline receiver]
      | none => #[]) ++
      match parent.original.components with
      | some components => #[.text " with old fields ", mkInline components]
      | none => #[]))
    out := out ++ parent.fields.flatMap fieldBlocks
  if !d.fieldsLabel.isEmpty then out := out.push (paragraph d.fieldsLabel)
  if d.original.kind == .«inductive» then
    out := out.push (.ol 1 (d.fields.map fun field => Lean.Doc.ListItem.mk (fieldBlocks field)))
  else out := out ++ d.fields.flatMap fieldBlocks
  return out

/-- Render a complete planned declaration, including its context, signature,
body, and fields. Embedding hosts may wrap these blocks in their own panel. -/
def declarationBlocksWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (d : PlannedDeclaration) : Array (VBlock g) :=
  #[.para #[.bold #[.text d.original.title]]] ++ declarationContentsWith mkInline mkBlock d

/-- Attachments share the owner's text alignment; the plan retains their
separate sources, occurrences and semantic references. -/
def attachedDeclarationBlocksWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (owner : PlannedDeclaration) (attachments : Array PlannedAttachment) : Array (VBlock g) :=
  declarationBlocksWith mkInline mkBlock owner ++ (attachments.flatMap fun item =>
    #[.para #[.bold #[.text item.caption]]] ++ declarationContentsWith mkInline mkBlock item.declaration)

/-- A declaration and its host-facing identity travel together, so repeated
placements can be distinguished without imposing a destination or action. -/
structure EmbeddedDeclaration (g : _root_.Verso.Doc.Genre) where
  blocks : Array (VBlock g)
  declarationId : String
  occurrenceKey : String

def embedDeclarationWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (d : PlannedDeclaration) : EmbeddedDeclaration g :=
  { blocks := declarationBlocksWith mkInline mkBlock d,
    declarationId := d.original.id, occurrenceKey := d.occurrenceKey }

def embedDeclaration {g : _root_.Verso.Doc.Genre}
    (d : PlannedDeclaration) : EmbeddedDeclaration g :=
  embedDeclarationWith formulaInline formulaBlock d

private partial def flattenInclusions (items : Array PlannedBlock) : Array PlannedBlock :=
  items.flatMap fun
    | .inclusion _ children => flattenInclusions children
    | item => #[item]

private partial def partWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (title : String) (items : Array PlannedBlock) :
    Except String (_root_.Verso.Doc.Part g) := do
  let mut content : Array (VBlock g) := #[]
  let mut subParts : Array (_root_.Verso.Doc.Part g) := #[]
  let mut sawSubpart := false
  for item in flattenInclusions items do
    match item with
    | .section _ subTitle _ children =>
      sawSubpart := true
      subParts := subParts.push (← partWith mkInline mkBlock subTitle children)
    | .editorialGroup _ heading note children =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content.push (.para #[.bold #[.text heading]])
      if !note.isEmpty then content := content.push (paragraph note)
      for child in children do
        let .declaration decl := child
          | throw "Editorial groups contain declarations only"
        content := content ++ declarationBlocksWith mkInline mkBlock decl
    | .declaration d =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content ++ declarationBlocksWith mkInline mkBlock d
    | .attachedDeclarations owner attachments =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content ++ attachedDeclarationBlocksWith mkInline mkBlock owner attachments
    | .paragraph s =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content.push (paragraph s)
    | .formula f =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content.push (mkBlock f)
    | .literal source =>
      if sawSubpart then throw s!"Content after a section in '{title}' cannot retain order in Verso Part"
      content := content.push (.para #[.code source.text])
    | .inclusion .. => unreachable!
  return .mk #[.text title] title none content subParts

/-- The source plan accompanies the Verso tree because the built-in generic
nodes do not carry source spans or binder IDs. -/
structure Projection (g : _root_.Verso.Doc.Genre) where
  document : _root_.Verso.Doc.Part g
  plan : PlannedDocument

def projectDocumentWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (plan : PlannedDocument) : Except String (Projection g) := do
  return { document := ← partWith mkInline mkBlock plan.title plan.blocks, plan }

def projectDocument {g : _root_.Verso.Doc.Genre}
    (plan : PlannedDocument) : Except String (Projection g) :=
  projectDocumentWith formulaInline formulaBlock plan

/-- An order-preserving fallback for documents whose parent content resumes
after a child section. Section headings become visible blocks instead of
native Verso subparts; the original plan retains section IDs and levels. -/
private partial def flatBlocksWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g) :
    Array PlannedBlock → Array (VBlock g)
  | items => items.flatMap fun
    | .section _ title _ children =>
        #[.para #[.bold #[.text title]]] ++ flatBlocksWith mkInline mkBlock children
    | .editorialGroup _ title note children =>
        #[.para #[.bold #[.text title]]] ++
          (if note.isEmpty then #[] else #[paragraph note]) ++
          flatBlocksWith mkInline mkBlock children
    | .declaration d => declarationBlocksWith mkInline mkBlock d
    | .attachedDeclarations owner attachments => attachedDeclarationBlocksWith mkInline mkBlock owner attachments
    | .paragraph s => #[paragraph s]
    | .formula f => #[mkBlock f]
    | .literal source => #[.para #[.code source.text]]
    | .inclusion _ children => flatBlocksWith mkInline mkBlock children

def projectFlatDocumentWith {g : _root_.Verso.Doc.Genre}
    (mkInline : Formula → VInline g) (mkBlock : Formula → VBlock g)
    (plan : PlannedDocument) : Projection g :=
  { document := .mk #[.text plan.title] plan.title none
      (flatBlocksWith mkInline mkBlock plan.blocks) #[], plan }

def projectFlatDocument {g : _root_.Verso.Doc.Genre}
    (plan : PlannedDocument) : Projection g :=
  projectFlatDocumentWith formulaInline formulaBlock plan

end LeanPrintVerso.Generic
