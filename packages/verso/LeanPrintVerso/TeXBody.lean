import LeanPrint.Core.Plan
import LeanPrintVerso.Generic
import LeanPrintVerso.Prose
import Verso.Output.TeX
import Verso.Doc.TeX

/-! A TeX projection of the canonical plan. Structural choices come from
`PlannedDocument`; this module emits embeddable content and its default style.
Document class, fonts, page geometry, running headers and the PDF process belong
to the host. See `LeanPrintVerso.Examples.Article` for a complete example. -/

namespace LeanPrintVerso.TeXBody

open Lean LeanPrint.Core
open Verso.Output

structure Result where
  body : TeX
  trace : Array Json
  /-- Offsets to pass when the host renders the next fragment. -/
  nextDeclarationOffset : Nat := 0
  /-- Primary numbering excludes subordinate attachments. -/
  nextHeadingOffset : Nat := 0
  nextSectionOffset : Nat := 0

def Result.asString (result : Result) : String := result.body.asString

/-- Host policy for independently rendered fragments. A nonempty namespace
uses host selection identities for anchors (structural occurrences for blocks
without a selection identity). Offsets count declarations/sections already
emitted by the host. Defaults preserve the complete-document rendering. -/
structure Options where
  anchorNamespace : String := ""
  declarationOffset : Nat := 0
  /-- Defaults to declarationOffset for hosts that do not use attachments. -/
  headingOffset : Option Nat := none
  sectionOffset : Nat := 0
  /-- Permit measured one-row alternatives for compact logical and field rows. -/
  compactRows : Bool := true
  deriving Inhabited

private structure RenderState where
  declarations : Nat := 0
  headings : Nat := 0
  sections : Nat := 0
  trace : Array Json := #[]
  declarationAnchors : Std.HashSet String := {}

private abbrev RenderM := StateT RenderState (Except String)

private def obj (fields : List (String × Json)) : Json := Json.mkObj fields

private def record (event : Json) : RenderM Unit :=
  modify fun state => { state with trace := state.trace.push event }

private def checkedMath (value : String) : Except String String := do
  if value.isEmpty then throw "Missing mathematical TeX leaf"
  return value

/-- Literal host text; prose cleanup is opt-in and never touches source. -/
def escapedText := Prose.text

private def prose := Prose.render

private def cmd (name : String) (args : Array TeX) : TeX :=
  .command name #[] args

private def seq (values : Array TeX) : TeX := .seq values

private def line (value : TeX) : TeX := seq #[value, .raw "\n"]

private def row (glyphs : Json) (label : String) (contents : TeX) : TeX :=
  line <| cmd "PrintRow" #[escapedText glyphs label, contents]

/-- Logical words belong to the statement text. Context and identity labels
use `row` and may occupy the outer gutter. -/
private def logicalRow (glyphs : Json) (label : String) (contents : TeX) : TeX :=
  line <| cmd "PrintLogicRow" #[escapedText glyphs label, contents]

private def logicalLabel (glyphs : Json) (label : String) : TeX :=
  cmd "PrintLogicLabel" #[escapedText glyphs label]

/-- TeX's line breaker can split a Lean fallback anywhere within a source
token. Escape each source character before adding the invisible breakpoint,
so a break never lands inside a Unicode or special-character TeX command. -/
private def breakableSource (source : String) : String := Id.run do
  let mut output := ""
  let mut previousTokenChar := false
  for char in source.toList do
    let whitespace := char == ' ' || char == '\n' || char == '\t' || char == '\r'
    if previousTokenChar && !whitespace then
      output := output ++ "\\allowbreak{}"
    let escaped := Verso.Doc.TeX.escapeForVerbatim char.toString
      |>.replace "&" "\\&" |>.replace "$" "\\$" |>.replace "%" "\\%"
      |>.replace "_" "\\_" |>.replace "^" "\\textasciicircum{}"
      |>.replace "~" "\\textasciitilde{}"
      |>.replace "<" "\\textless{}" |>.replace ">" "\\textgreater{}"
    output := output ++ escaped
    previousTokenChar := !whitespace
  return output

private def part (glyphs : Json) : LeanPrintVerso.Generic.PartView → Except String TeX
  | .math tex => do
    let tex ← checkedMath tex
    return seq #[.raw "\\(", .raw (Prose.mathGlyphs glyphs tex), .raw "\\)"]
  | .fallback lean =>
    return cmd "texttt" #[.raw (breakableSource lean)]

private def traceFormula (path : String) (f : Formula) : Json :=
  let fields := [("kind", toJson "formula"), ("path", toJson path),
    ("tex", toJson f.tex), ("leanFallback", toJson f.leanFallback)]
  let fields := match f.equation with
    | none => fields
    | some equation => fields ++ [("equation", obj [
        ("lhs", obj [("tex", toJson equation.lhs.tex),
          ("leanFallback", toJson equation.lhs.leanFallback)]),
        ("rhs", obj [("tex", toJson equation.rhs.tex),
          ("leanFallback", toJson equation.rhs.leanFallback)])])]
  obj fields

private def formulaInline (glyphs : Json) (f : Formula) (path : String)
    (trace : Bool := true) : RenderM TeX := do
  if trace then record (traceFormula path f)
  match LeanPrintVerso.Generic.formulaView f with
  | .single view =>
    match part glyphs view with
    | .ok output => return output
    | .error message => throw message
  | .splitEquation lhs rhs =>
    let l ← match part glyphs lhs with
      | .ok output => pure output
      | .error message => throw message
    let r ← match part glyphs rhs with
      | .ok output => pure output
      | .error message => throw message
    return seq #[l, .raw "\\(\\mathrel{:=}\\)", r]

private def formulaDisplay (glyphs : Json) (f : Formula) (path : String) : RenderM TeX := do
  record (traceFormula path f)
  match LeanPrintVerso.Generic.formulaView f with
  | .single (.math tex) =>
    let tex ← match checkedMath tex with
      | .ok value => pure value
      | .error message => throw message
    return line <| cmd "PrintDisplay" #[.raw (Prose.mathGlyphs glyphs tex)]
  | .single (.fallback _) | .splitEquation .. =>
    return row glyphs "" (← formulaInline glyphs f path false)

/-- A condition item begins with display-sized mathematics in the bullet's
paragraph. Non-math fragments retain the same typed fallback used elsewhere. -/
private def formulaItem (glyphs : Json) (f : Formula) (path : String) : RenderM TeX := do
  match LeanPrintVerso.Generic.formulaView f with
  | .single (.math tex) =>
    let tex ← match checkedMath tex with
      | .ok value => pure value
      | .error message => throw message
    return seq #[.raw "\\(\\displaystyle ", .raw (Prose.mathGlyphs glyphs tex), .raw "\\)"]
  | .single (.fallback _) | .splitEquation .. =>
    return ← formulaInline glyphs f path false

private def joinedBindings (glyphs : Json) (bindings : Array PlannedBinding)
    (path : String) : RenderM TeX := do
  let mut values : Array TeX := #[]
  for i in [:bindings.size] do
    if i > 0 then values := values.push (.raw ";\\quad ")
    values := values.push (← formulaInline glyphs bindings[i]!.formula s!"{path}/binding/{i}")
  return seq values

/-- TeX layout alternatives assembled from one traversal of the planned tree.
The scope pieces let an enclosing scope join adjacent introductions without
visiting the child again or recording its formula a second time. -/
private structure ScopePieces where
  /-- Sentence form used only after an enclosing introduction. -/
  inlineHead : TeX
  remainder : TeX

private structure RenderedLogical where
  block : TeX
  oneLine : Option TeX := none
  /-- Starts in the current list paragraph, so the bullet shares its first line. -/
  item : Option TeX := none
  scope : Option ScopePieces := none

private def measured (candidate fitted expanded : TeX) : TeX :=
  cmd "PrintMeasured" #[candidate, fitted, expanded]

/-- A list item owns its marker on the first line. A tall but width-fitting
formula stays on that line; TeX then sizes the line from its actual box. -/
private def measuredItem (candidate fitted expanded : TeX) : TeX :=
  cmd "PrintMeasuredItem" #[candidate, fitted, expanded]

private def continuedScopeLabel : String → String
  | "For every" => "for every"
  | "There exists" => "there exists"
  | "There exist" => "there exist"
  | label => label

private def inlineScopeHead (glyphs : Json) (label : String)
    (bindings : TeX) (continuation : String) (conditionList : Bool := false)
    (continued : Bool := false) : TeX :=
  seq #[logicalLabel glyphs label, .raw "\\enspace ", bindings,
    if continuation.isEmpty then .empty else
      seq #[.raw (if continued && conditionList then ",\\enspace " else "\\enspace "),
        logicalLabel glyphs continuation],
    if conditionList then .raw ":" else .empty]

private partial def logical (options : Options) (glyphs : Json) (node : PlannedLogical)
    (path : String) : RenderM RenderedLogical := do
  match node with
  | .formula f =>
    let rendered ← formulaDisplay glyphs f (path ++ "/expr")
    let inline ← formulaInline glyphs f (path ++ "/expr") false
    let itemFormula ← formulaItem glyphs f (path ++ "/expr")
    let block := if f.equation.isSome then rendered else logicalRow glyphs "" rendered
    let item := line <| measuredItem itemFormula
      (logicalRow glyphs "" (.raw "\\usebox{\\PrintInlineBox}")) block
    return ⟨block, some inline, some item, none⟩
  | .letBindings label bindings body =>
    record <| obj [("kind", toJson "let"), ("path", toJson path),
      ("label", toJson label), ("binderIds", toJson (bindings.map (·.id)))]
    let shown ← joinedBindings glyphs bindings path
    let renderedBody ← logical options glyphs body (path ++ "/body")
    return {block := seq #[logicalRow glyphs label shown, renderedBody.block]}
  | .scope label _ bindings continuation body compactBody joinNextScope =>
    record <| obj [("kind", toJson "scope"), ("path", toJson path),
      ("label", toJson label), ("continuation", toJson continuation),
      ("binderIds", toJson (bindings.map (·.id)))]
    let shown ← joinedBindings glyphs bindings path
    let conditionList := !continuation.isEmpty &&
      (match body with | .group .sequence .. => true | _ => false)
    let ending := if continuation.isEmpty then TeX.empty else
      -- The chosen continuation is a separate phrase. A break before it
      -- keeps deeply nested existential rows within the current line width.
      seq #[.raw "\\allowbreak\\enspace ", logicalLabel glyphs continuation,
        if conditionList then .raw ":" else .empty]
    let inlineHead := inlineScopeHead glyphs label shown continuation conditionList
    -- Keep the visible introduction with the first line of its scope. TeX's
    -- \nobreak alone cannot prevent mdframed from starting on the next page.
    let head := seq #[.raw "\\PrintScopeNeedspace\n",
      logicalRow glyphs label (seq #[shown, ending])]
    let printedBody ← logical options glyphs body (path ++ "/body")
    let framed := seq #[head, .raw "\\nobreak\n",
      .environment "PrintScope" #[] #[] #[printedBody.block]]
    let remainder := seq #[.raw "\\nobreak\n",
      .environment "PrintScope" #[] #[] #[printedBody.block]]
    let continuedHead := inlineScopeHead glyphs (continuedScopeLabel label) shown continuation conditionList true
    let pieces : ScopePieces := ⟨continuedHead, remainder⟩
    if options.compactRows && compactBody && !bindings.isEmpty then
      if let some inline := printedBody.oneLine then
        let separator := if continuation.isEmpty then ",\\quad " else "\\quad "
        let compact := seq #[inlineHead, .raw separator, inline]
        let fitted := logicalRow glyphs "" (.raw "\\usebox{\\PrintInlineBox}")
        return ⟨measured compact fitted framed, some compact, none, some pieces⟩
    if options.compactRows && joinNextScope then
      if let some child := printedBody.scope then
        -- A joined introduction is still two clauses. Keep their boundary
        -- visible when physical width permits the one-line alternative.
        let separator := if continuation.isEmpty then ";\\enspace " else "\\enspace "
        let candidate := seq #[inlineHead, .raw separator, child.inlineHead]
        let fitted := seq #[logicalRow glyphs "" (.raw "\\usebox{\\PrintInlineBox}"), child.remainder]
        let expanded := seq #[head, .raw "\\nobreak\n", printedBody.block]
        return ⟨measured candidate fitted expanded, none, none, some pieces⟩
    return {block := framed, scope := some pieces}
  | .assumption label bindings premises continuation body =>
    if premises.size != bindings.size then
      throw "Planned assumption premise/binding count mismatch"
    record <| obj [("kind", toJson "assumption"), ("path", toJson path),
      ("label", toJson label), ("continuation", toJson continuation),
      ("binderIds", toJson (bindings.map (·.id)))]
    let mut rendered : Array TeX := #[]
    let mut premiseInline : Option TeX := none
    for i in [:premises.size] do
      if premises.size > 1 then rendered := rendered.push (.raw "\\item ")
      let item ← logical options glyphs premises[i]! s!"{path}/premise/{i}"
      if premises.size == 1 then premiseInline := item.oneLine
      -- A condition's list marker belongs to its first visible line. Atomic
      -- premises provide a measured item form for exactly this context.
      rendered := rendered.push (if premises.size > 1 then item.item.getD item.block else item.block)
    let renderedPremises := if premises.size > 1 then
      TeX.environment "PrintConditions" #[] #[] rendered else seq rendered
    let ending := if continuation.isEmpty then TeX.empty else
      logicalRow glyphs continuation .empty
    let renderedBody ← logical options glyphs body (path ++ "/body")
    let expanded := seq #[.raw "\\PrintScopeNeedspace\n", logicalRow glyphs label .empty,
      .raw "\\nobreak\n",
      .environment "PrintScope" #[] #[]
        #[renderedPremises, ending, renderedBody.block]]
    if options.compactRows && premises.size == 1 then
      if let (some premise, some conclusion) := (premiseInline, renderedBody.oneLine) then
        let candidate := seq #[logicalLabel glyphs label, .raw "\\enspace ", premise,
          .raw ",\\enspace ",
          if continuation.isEmpty then .empty else
            seq #[logicalLabel glyphs continuation, .raw "\\enspace "],
          conclusion]
        let fitted := logicalRow glyphs "" (.raw "\\usebox{\\PrintInlineBox}")
        return {block := measured candidate fitted expanded}
    return {block := expanded}
  | .group role label children =>
    if children.isEmpty then throw "Empty planned logical group"
    record <| obj [("kind", toJson "group"), ("path", toJson path),
      ("role", toJson role.wireName), ("label", toJson label)]
    let env := if role == .sequence then "PrintConditions" else "enumerate"
    let mut items : Array TeX := #[]
    for i in [:children.size] do
      if role == .sequence && i > 0 && (match children[i - 1]!, children[i]! with
          | .formula _, .formula _ => false | _, _ => true) then
        items := items.push (.raw "\\PrintConditionGap\n")
      items := items.push (.raw "\\item ")
      let child ← logical options glyphs children[i]! s!"{path}/child/{i}"
      items := items.push (child.item.getD child.block)
    return {block := seq #[(if label.isEmpty then .empty else
      seq #[logicalRow glyphs label .empty, .raw "\\PrintKeepNext\n"]),
      .environment env #[] #[] items]}

private def contextRows (glyphs : Json) (rows : Array ContextRow)
    (path : String) : RenderM TeX := do
  let mut output : Array TeX := #[]
  for i in [:rows.size] do
    output := output.push <| row glyphs rows[i]!.label
      (← joinedBindings glyphs rows[i]!.bindings s!"{path}/{i}")
  return seq output

private def field (options : Options) (glyphs : Json) (value : PlannedField)
    (path : String) : RenderM TeX := do
  record <| obj [("kind", toJson "field"), ("path", toJson path),
    ("id", toJson value.original.id)]
  let name := Prose.identifier value.presentation.caption
  let described := !value.presentation.caption.isEmpty && !value.presentation.description.isEmpty
  let heading := if described then
    line <| cmd "PrintFieldDescription" #[name, prose glyphs value.presentation.description]
    else if value.presentation.caption.isEmpty then TeX.empty else
    line <| cmd "PrintFieldCaption" #[name]
  let comment := if described || value.presentation.description.isEmpty then TeX.empty else
    line <| cmd "PrintComment" #[prose glyphs value.presentation.description]
  let body ← logical options glyphs value.body (path ++ "/body")
  let expanded := seq #[heading, comment, body.block]
  let shown :=
    if options.compactRows && value.inlineCandidate && value.presentation.description.isEmpty then
      if let some inline := body.oneLine then
        let caption := if value.presentation.caption.isEmpty then TeX.empty else
          seq #[.raw "{\\small\\color{leanname}\\mdseries\\sffamily ",
            name, .raw "}\\hspace{4mm}"]
        let candidate := seq #[caption, inline]
        let fitted := line <| cmd "PrintFieldInline" #[.raw "\\usebox{\\PrintInlineBox}"]
        measured candidate fitted expanded
      else expanded
    else expanded
  -- The boundary belongs to the field, so a page break cannot strand it
  -- above the next field's caption or first mathematical line.
  return line <| cmd "KeepIfFits"
    #[seq #[line <| cmd "PrintFieldBoundary" #[], shown]]

private def labelHex (value : String) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut result := ""
  for byte in value.toUTF8.data do
    result := result.push digits[byte.toNat / 16]!
    result := result.push digits[byte.toNat % 16]!
  return result

/-- Safe, injective TeX anchor suffix. Namespace and identity are encoded
separately as UTF-8 hex; selection and structural identities cannot alias.
The empty namespace retains the original complete-document anchor scheme. -/
def declarationAnchor (value : PlannedDeclaration) (options : Options := {}) : String :=
  if options.anchorNamespace.isEmpty then labelHex value.occurrenceKey else
    let identity := if value.original.selectionKey.isEmpty then
      "occurrence:" ++ labelHex value.occurrenceKey else
      "selection:" ++ labelHex value.original.selectionKey
    "host:" ++ labelHex options.anchorNamespace ++ ":" ++ identity

/-- Resolve a declaration's start label using the same host policy as rendering. -/
def declarationLabel (value : PlannedDeclaration) (options : Options := {}) : String :=
  "decl:" ++ declarationAnchor value options

/-- Resolve a declaration's end label using the same host policy as rendering. -/
def declarationEndLabel (value : PlannedDeclaration) (options : Options := {}) : String :=
  "decl-end:" ++ declarationAnchor value options

/-- Hyperref destinations belong to the composed host document. When available,
give each namespaced boundary its own destination instead of inheriting the
host's preceding section target. Hosts without hyperref still get plain labels. -/
private def anchorLabel (name : String) (options : Options) : TeX :=
  seq #[if options.anchorNamespace.isEmpty then .empty else
      .raw "\\ifdefined\\phantomsection\\phantomsection\\fi\n",
    cmd "label" #[.raw name]]

private def shortName (name : String) : String :=
  (name.splitOn ".").getLast!

private def declaration (options : Options) (glyphs : Json) (value : PlannedDeclaration)
    (number : Nat) (path : String) (grouped : Bool := false)
    (attachmentCaption : Option String := none) : RenderM TeX := do
  let key := value.occurrenceKey
  let anchor := declarationAnchor value options
  if (← get).declarationAnchors.contains anchor then
    throw s!"Duplicate declaration anchor: {anchor}; use distinct host selection identities or namespaces"
  modify fun state => { state with declarationAnchors := state.declarationAnchors.insert anchor }
  record <| obj [("kind", toJson "declaration"), ("path", toJson path),
    ("id", toJson value.original.id), ("occurrenceKey", toJson key)]
  let numberText := if number < 10 then "0" ++ toString number else toString number
  let mut output : Array TeX := #[]
  if attachmentCaption.isNone && !grouped then
    output := output.push <| line <| cmd "PrintHeading"
      #[.raw numberText, escapedText glyphs value.original.title]
  output := output.push <| line <| anchorLabel (declarationLabel value options) options
  if !value.original.doc.isEmpty then
    output := output.push <| line <| cmd "PrintComment" #[prose glyphs value.original.doc]
  if attachmentCaption.isNone then
    output := output.push <| line <| cmd "PrintIdentity"
      #[.raw "Lean", cmd "textcolor" #[.raw "leanname",
        cmd "textsf" #[Prose.identifier (shortName value.original.id)]]]
  if let some signature := value.introduction.signature then
    output := output.push <| line <| cmd "PrintIdentity"
      #[.raw "Notation", ← formulaInline glyphs signature
        (path ++ "/introduction/signature")]
  output := output.push (.raw "\\smallskip\n")
  match value.original.kind with
  | .literal =>
    if let some lead := value.introduction.lead then
      output := output.push (← formulaDisplay glyphs lead (path ++ "/introduction/lead"))
    if !value.introduction.label.isEmpty then
      output := output.push (row glyphs value.introduction.label .empty)
    if let some written := value.original.writtenAs then
      output := output.push (← formulaDisplay glyphs written (path ++ "/writtenAs"))
    if let some source := value.original.source then
      output := output.push <| .environment "quote" #[] #[]
        #[.raw "\\ttfamily ", escapedText glyphs source.text]
  | .theorem =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    if let some lead := value.introduction.lead then
      output := output.push (← formulaDisplay glyphs lead (path ++ "/introduction/lead"))
    let rendered ← logical options glyphs value.displayBody (path ++ "/displayBody")
    let statement : TeX := .environment "PrintStatement" #[] #[] #[rendered.block]
    output := output.push <| if value.introduction.label.isEmpty then statement else
      line <| cmd "PrintWithMarginLabel"
        #[escapedText glyphs value.introduction.label, statement]
  | .definition =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    if let some lead := value.introduction.lead then
      output := output.push (← formulaDisplay glyphs lead (path ++ "/introduction/lead"))
    let rendered ← logical options glyphs value.displayBody (path ++ "/displayBody")
    let label := if attachmentCaption.isSome && value.original.relationship.isSome then
      "Coercions" else attachmentCaption.getD value.introduction.label
    output := output.push <| if label.isEmpty then rendered.block else
      line <| cmd "PrintWithMarginLabel"
        #[escapedText glyphs label, rendered.block]
  | .structure =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    if let some lead := value.introduction.lead then
      output := output.push (← formulaDisplay glyphs lead (path ++ "/introduction/lead"))
    if !value.introduction.label.isEmpty then
      output := output.push (row glyphs value.introduction.label .empty)
    for i in [:value.parents.size] do
      let parent := value.parents[i]!
      let mut summary ← formulaInline glyphs parent.original.type s!"{path}/parent/{i}/type"
      if let some receiver := parent.original.receiver then
        summary := seq #[summary, .raw "\\enspace ", logicalLabel glyphs "as",
          .raw "\\enspace ", ← formulaInline glyphs receiver s!"{path}/parent/{i}/receiver"]
      let mut body := #[row glyphs "Extends" summary]
      if let some components := parent.original.components then
        body := body.push <| logicalRow glyphs "with old fields"
          (← formulaInline glyphs components s!"{path}/parent/{i}/components")
      if !parent.fields.isEmpty then
        body := body.push <| logicalRow glyphs "Inherited fields" .empty
      for j in [:parent.fields.size] do
        body := body.push (← field options glyphs parent.fields[j]! s!"{path}/parent/{i}/field/{j}")
      output := output.push (seq body)
    if !value.fields.isEmpty then
      output := output.push <| logicalRow glyphs value.fieldsLabel .empty
      for i in [:value.fields.size] do
        let rendered ← field options glyphs value.fields[i]! s!"{path}/field/{i}"
        output := output.push rendered
  output := output.push <| anchorLabel (declarationEndLabel value options) options
  return line <| cmd "KeepIfFits" #[seq output]

private partial def blocks (options : Options) (glyphs : Json) (items : Array PlannedBlock)
    (basePath : String) (leadingHeadings : Array TeX := #[])
    (grouped : Bool := false) : RenderM TeX := do
  let mut output : Array TeX := #[]
  let mut pending := leadingHeadings
  for i in [:items.size] do
    let path := s!"{basePath}/{i}"
    match items[i]! with
    | .declaration value =>
      let state ← get
      let number := state.headings + 1
      modify fun state => {state with declarations := state.declarations + 1, headings := number}
      -- A requested page break belongs before the section title too.
      if value.original.newPage && state.declarations > 0 then
        output := output.push (.raw "\\clearpage\n")
      let rendered ← declaration options glyphs value number (path ++ "/declaration") grouped
      if pending.isEmpty then
        output := output.push rendered
      else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, rendered]
        pending := #[]
    | .attachedDeclarations owner attachments =>
      let state ← get
      let number := state.headings + 1
      modify fun state => {state with declarations := state.declarations + 1, headings := number}
      if owner.original.newPage && state.declarations > 0 then output := output.push (.raw "\\clearpage\n")
      let principal ← declaration options glyphs owner number (path ++ "/owner/declaration")
      if pending.isEmpty then output := output.push principal else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, principal]
        pending := #[]
      for j in [:attachments.size] do
        let item := attachments[j]!
        modify fun state => {state with declarations := state.declarations + 1}
        if item.declaration.original.newPage then output := output.push (.raw "\\clearpage\n")
        let rendered ← declaration options glyphs item.declaration number
          s!"{path}/attachment/{j}/declaration" (attachmentCaption := some item.caption)
        output := output.push rendered
    | .paragraph text =>
      let rendered := line <| cmd "PrintComment" #[prose glyphs text]
      if pending.isEmpty then
        output := output.push rendered
      else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, rendered]
        pending := #[]
    | .formula formula =>
      let rendered ← formulaDisplay glyphs formula (path ++ "/expr")
      if pending.isEmpty then
        output := output.push rendered
      else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, rendered]
        pending := #[]
    | .literal source =>
      let rendered := TeX.environment "quote" #[] #[]
        #[.raw "\\ttfamily ", escapedText glyphs source.text]
      if pending.isEmpty then
        output := output.push rendered
      else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, rendered]
        pending := #[]
    | .section _ title _ children =>
      let state ← get
      let number := state.sections + 1
      modify fun state => {state with sections := number}
      let heading := line <| cmd "PrintSection"
        #[.raw (toString number), escapedText glyphs title]
      -- Keep only the heading and first actual child together.  The rest of
      -- a long section must remain free to cross pages.
      output := output.push (← blocks options glyphs children (path ++ "/child") (pending.push heading))
      pending := #[]
    | .editorialGroup _ title note children =>
      let first := (← get).headings + 1
      let last := first + children.size - 1
      let heading := line <| cmd "PrintHeading" #[.raw s!"{first}--{last}", escapedText glyphs title]
      let headings := if note.isEmpty then pending.push heading else
        (pending.push heading).push (line <| cmd "PrintComment" #[prose glyphs note])
      output := output.push (← blocks options glyphs children (path ++ "/child") headings true)
      pending := #[]
    | .inclusion _ children =>
      output := output.push (← blocks options glyphs children (path ++ "/child") pending)
      pending := #[]
  -- Empty sections and inclusions still emit their headings in order.
  if !pending.isEmpty then
    output := output.push (seq pending)
  return seq output

/-- Default component macros. The host loads xcolor, amsmath, amssymb,
needspace, enumitem, mdframed and breqn before this style. It may instead supply
compatible definitions of these Print* and Keep* commands. No document class,
fonts, geometry, running header or document environment is installed here. -/
def defaultStyle : String := r###"\definecolor{ink}{HTML}{34343A}
\definecolor{muted}{HTML}{696970}
\definecolor{rule}{HTML}{D6D6DC}
\definecolor{leanname}{HTML}{1765A3}
\newlength{\PrintRowSep}
\setlength{\PrintRowSep}{3pt}
\newsavebox{\PrintInlineBox}
% TeX makes the physical choice after measuring the actual font and line width.
% A tall formula keeps its expanded layout even when its width would fit.
\newcommand{\PrintMeasured}[3]{\sbox{\PrintInlineBox}{#1}%
  \ifdim\wd\PrintInlineBox<\linewidth
    \ifdim\dimexpr\ht\PrintInlineBox+\dp\PrintInlineBox\relax<2\baselineskip #2\else #3\fi
  \else #3\fi}
\newcommand{\PrintMeasuredItem}[3]{\sbox{\PrintInlineBox}{#1}%
  \ifdim\wd\PrintInlineBox<\linewidth #2\else #3\fi}
\newcommand{\PrintFieldInline}[1]{\PrintRow{}{#1}}
\newcommand{\PrintConditionGap}{\par\addvspace{\PrintRowSep}}
% A planned definition label belongs to the first visible body row. Keeping
% the pending label local makes measuring an alternative side-effect free.
\let\PrintPendingMargin\empty
\newcommand{\PrintWithMarginLabel}[2]{\begingroup\def\PrintPendingMargin{#1}#2\endgroup}
\newsavebox{\PrintMeasureBox}
\newcommand{\PrintUnboxed}[1]{\par #1\par}
\newcommand{\KeepBlock}[2]{\par\begingroup\setbox\PrintMeasureBox=\vbox{\hsize=\linewidth\let\KeepIfFits\PrintUnboxed #2\par}\ifdim\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox\relax<#1\textheight\Needspace{\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox+6pt\relax}\fi #2\par\endgroup}
\newcommand{\KeepIfFits}[1]{\KeepBlock{0.70}{#1}}
% Keep a section title with its first block when both fit on one page.
% Oversized first blocks start on a fresh page and may then split naturally.
\newsavebox{\PrintSectionMeasureBox}
\newcommand{\KeepSectionFirst}[2]{\par\begingroup
  \setbox\PrintSectionMeasureBox=\vbox{\hsize=\linewidth\let\KeepIfFits\PrintUnboxed #1#2\par}%
  \ifdim\dimexpr\ht\PrintSectionMeasureBox+\dp\PrintSectionMeasureBox\relax<\textheight
    \Needspace{\dimexpr\ht\PrintSectionMeasureBox+\dp\PrintSectionMeasureBox+6pt\relax}%
    % The section measurement already decided where the first block belongs.
    % A second independent KeepIfFits check can move that block alone.
    #1{\let\KeepIfFits\PrintUnboxed #2}%
  \else
    \clearpage
    #1{\let\KeepIfFits\PrintUnboxed #2}%
  \fi\par\endgroup}
\newcommand{\PrintHeading}[2]{\par\Needspace{6\baselineskip}\addvspace{11pt}\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{12}{15}\selectfont\bfseries #2\par}\nobreak\vspace{3pt}}
% Hosts may observe real section placement without making the embeddable body
% choose a running-head policy. Marks inside discarded measurement boxes do not
% enter the page's mark stream.
\providecommand{\PrintSectionMark}[1]{}
\newcommand{\PrintSection}[2]{\par\Needspace{8\baselineskip}\addvspace{20pt}\PrintSectionMark{#2}\noindent\llap{\small\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{15}{18}\selectfont\sffamily\bfseries #2\par}\nobreak\vspace{5pt}{\color{rule}\hrule}\nobreak\vspace{5pt}}
\newcommand{\PrintIdentity}[2]{\par\nobreak\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\small #2}\par\nobreak}
\newcommand{\PrintComment}[1]{{\small\color{muted}#1\par}\nobreak\vspace{4pt}}
% Context labels may occupy the gutter; logical labels are body text. Both row
% kinds share the handling of pending introduction captions and list markers.
% Immediately after \item, starting a paragraph attaches its marker to the
% first visible row. A bottom-aligned gutter box shares that row's baseline.
\makeatletter
% A following list must preserve a semantic heading's nonbreaking boundary.
\newcommand{\PrintKeepNext}{\nobreak\@nobreaktrue}
\newcommand{\PrintGutter}[1]{\llap{\parbox[b]{25mm}{\raggedleft\sffamily\footnotesize\color{muted}\strut #1}\hspace{5mm}}}
\newcommand{\PrintInlineRowLabel}[1]{\if\relax\detokenize{#1}\relax\else{\sffamily\footnotesize\color{muted}#1}\enspace\fi}
\newcommand{\PrintLogicLabel}[1]{{\normalfont\normalsize #1}}
\newcommand{\PrintBodyLabel}[2]{\if\relax\detokenize{#2}\relax\else
  \ifnum#1=0 \PrintInlineRowLabel{#2}\else\PrintLogicLabel{#2}\enspace\fi\fi}
\newcommand{\PrintBodyRow}[3]{%
  \if@inlabel
    \noindent
    \ifx\PrintPendingMargin\empty\else
      \PrintInlineRowLabel{\PrintPendingMargin}\let\PrintPendingMargin\empty
    \fi
    \begingroup\raggedright\PrintBodyLabel{#1}{#2}#3\par\endgroup
  \else
    \par\addvspace{\PrintRowSep}\noindent
    \ifx\PrintPendingMargin\empty
      \ifnum#1=0 \PrintGutter{#2}\fi
      \begingroup\raggedright
        \ifnum#1=1 \PrintBodyLabel{#1}{#2}\fi #3\par\endgroup
    \else
      \PrintGutter{\PrintPendingMargin}\let\PrintPendingMargin\empty
      \begingroup\raggedright\PrintBodyLabel{#1}{#2}#3\par\endgroup
    \fi
  \fi\par}
\newcommand{\PrintRow}[2]{\PrintBodyRow{0}{#1}{#2}}
\newcommand{\PrintLogicRow}[2]{\PrintBodyRow{1}{#1}{#2}}
\makeatother
% An explicit document asset may provide its own PrintDisplay.
\providecommand{\PrintDisplay}[1]{\begingroup\setbox0=\hbox{$\displaystyle #1$}\ifdim\wd0>\dimexpr\linewidth-\mathindent\relax\setlength{\abovedisplayskip}{0pt}\setlength{\belowdisplayskip}{0pt}\setlength{\abovedisplayshortskip}{0pt}\setlength{\belowdisplayshortskip}{0pt}\begin{dmath*}[indentstep=1.5em,compact]#1\end{dmath*}\else\ifhmode\else\noindent\fi\hspace*{\mathindent}\(\displaystyle #1\)\par\fi\endgroup}
\newcommand{\PrintFieldBoundary}{\par\addvspace{5pt}\Needspace{3\baselineskip}{\color{rule}\hrule height .35pt}\nobreak\vspace{3pt}}
\newcommand{\PrintFieldCaption}[1]{\PrintRow{}{{\small\color{leanname}\mdseries\sffamily #1}}\nobreak}
\newcommand{\PrintFieldDescription}[2]{\PrintRow{}{{\small\color{leanname}\mdseries\sffamily #1:} {\color{muted}#2}}\nobreak}
\newsavebox{\PrintCompactBox}
\newcommand{\PrintCompact}[2]{\sbox{\PrintCompactBox}{#1}\ifdim\wd\PrintCompactBox<\linewidth\ifdim\dimexpr\ht\PrintCompactBox+\dp\PrintCompactBox\relax>2\baselineskip #2\else\PrintRow{}{\usebox{\PrintCompactBox}}\fi\else #2\fi}
\setlistdepth{32}
\newmdenv[leftline=true,rightline=false,topline=false,bottomline=false,linecolor=rule,linewidth=.7pt,innerleftmargin=6pt,innerrightmargin=0pt,innertopmargin=\PrintRowSep,innerbottommargin=0pt,skipabove=\PrintRowSep,skipbelow=0pt]{PrintScopeFrame}
\newcount\PrintScopeDepth
\makeatletter
\newcommand{\PrintScopeNeedspace}{\if@inlabel\else\ifnum\PrintScopeDepth=0\Needspace{4\baselineskip}\fi\fi}
\makeatother
% Only the outer scope needs a breakable frame. Logical nesting stays in the
% plan, but repeated quantifiers/antecedents do not consume another column of
% page width; actual alternatives still indent through PrintConditions.
% Nested scopes are paragraph groups, not empty list items. List defaults must
% not add an unrelated paragraph gap or suppress the first line's baseline.
\newenvironment{PrintScope}{%
  \ifnum\PrintScopeDepth>0
    \def\PrintCloseScope{\par}%
    \par
  \else
    \def\PrintCloseScope{\end{PrintScopeFrame}}%
    \begin{PrintScopeFrame}%
  \fi\advance\PrintScopeDepth by 1\relax
  \PrintKeepNext
}{\PrintCloseScope}
\newenvironment{PrintStatement}{\par\addvspace{5pt}}{\par\addvspace{3pt}}
\newenvironment{PrintConditions}{\begin{list}{\textcolor{muted}{\scriptsize$\bullet$}}{\setlength{\leftmargin}{9pt}\setlength{\labelwidth}{4pt}\setlength{\labelsep}{5pt}\setlength{\topsep}{\PrintRowSep}\setlength{\partopsep}{0pt}\setlength{\parsep}{0pt}\setlength{\itemsep}{\PrintRowSep}}}{\end{list}}
"###

/-- Project an already planned document to embeddable native Verso TeX.
The host includes `document.assets.texPreamble` and the component style in its
preamble, and inserts `body` inside its own document environment. -/
def renderWithTrace (document : PlannedDocument) (options : Options := {}) : Except String Result := do
  validatePlannedDocument document
  let (body, state) ← (blocks options document.assets.glyphs document.blocks "block").run {
    declarations := options.declarationOffset, headings := options.headingOffset.getD options.declarationOffset,
    sections := options.sectionOffset }
  return {
    body, trace := state.trace
    nextDeclarationOffset := state.declarations
    nextHeadingOffset := state.headings
    nextSectionOffset := state.sections }

def render (document : PlannedDocument) (options : Options := {}) : Except String Verso.Output.TeX :=
  renderWithTrace document options |>.map (·.body)

end LeanPrintVerso.TeXBody
