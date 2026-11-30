import LeanPrint.Core.Plan
import LeanTeX.Basic
import LeanPrintVerso.Generic
import LeanPrintVerso.Prose
import Verso.Output.TeX

/-! A TeX projection of the canonical plan. Structural choices come from
`PlannedDocument`; this module emits embeddable content and its default style.
Document class, fonts, page geometry, running headers and the PDF process belong
to the host. See `LeanPrintVerso.Examples.Article` for a complete example. -/

namespace LeanPrintVerso.TeXBody

open Lean LeanPrint.Core
open Verso.Output

/-- A checked theorem body, with optional paragraph forms for embedding in host
prose. Both forms come from the same logical traversal and retain block fallback. -/
structure StatementFragment where
  occurrenceKey : String
  block : TeX
  paragraph : Option TeX := none
  continuedParagraph : Option TeX := none
  /-- Block content whose first logical caption can follow host prose. -/
  continuedBlock : Option TeX := none
  letIntroductions : Option TeX := none
  afterLetBlock : Option TeX := none
  afterLetParagraph : Option TeX := none
  afterLetContinued : Option TeX := none

structure Result where
  body : TeX
  trace : Array Json
  statements : Array StatementFragment := #[]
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
  /-- Compose linear scope chains and atomic logical groups as wrapping paragraphs.
  Tall mathematics still uses the expanded layout. Ignored when compactRows is false. -/
  wrapRows : Bool := false
  deriving Inhabited

private structure RenderState where
  declarations : Nat := 0
  headings : Nat := 0
  sections : Nat := 0
  trace : Array Json := #[]
  statements : Array StatementFragment := #[]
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
    output := output ++ LeanTeX.escapeLeanText char.toString
    previousTokenChar := !whitespace
  return output

private partial def mathFragment (glyphs : Json) : MathFragment → String
  | .text tex => Prose.mathGlyphs glyphs tex
  | .fallback tex lean =>
    if tex == "\\LeanCode{" ++ LeanTeX.escapeLeanText lean ++ "}" then
      "\\PrintMathCode{" ++ breakableSource lean ++ "}"
    else Prose.mathGlyphs glyphs tex
  | .reference _ children | .group children =>
    String.join (children.toList.map (mathFragment glyphs))

/-- Only typed fallback leaves receive native code layout. Mathematical text
and navigation identities stay in the canonical formula and its trace. -/
private def mathTex (glyphs : Json) (tex : String) (fragments : Array MathFragment) : String :=
  if fragments.isEmpty then Prose.mathGlyphs glyphs tex else
    String.join (fragments.toList.map (mathFragment glyphs))

private def formulaMathTex (glyphs : Json) (f : Formula) : String :=
  if !f.fragments.isEmpty then mathTex glyphs f.tex f.fragments else
    match f.equation with
    | none => mathTex glyphs f.tex #[]
    | some equation =>
      mathTex glyphs equation.lhs.tex equation.lhs.fragments ++ " := " ++
        mathTex glyphs equation.rhs.tex equation.rhs.fragments

private def part (glyphs : Json) (value : LeanPrintVerso.Generic.PartView)
    (fragments : Array MathFragment := #[]) : Except String TeX :=
  match value with
  | .math tex => do
    let tex ← checkedMath tex
    return seq #[.raw "\\(", .raw (mathTex glyphs tex fragments), .raw "\\)"]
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
  | .single (.math _) =>
    let tex ← match checkedMath (formulaMathTex glyphs f) with
      | .ok value => pure value
      | .error message => throw message
    return seq #[.raw "\\(", .raw tex, .raw "\\)"]
  | .single view =>
    match part glyphs view with
    | .ok output => return output
    | .error message => throw message
  | .splitEquation lhs rhs =>
    let l ← match part glyphs lhs (f.equation.map (·.lhs.fragments) |>.getD #[]) with
      | .ok output => pure output
      | .error message => throw message
    let r ← match part glyphs rhs (f.equation.map (·.rhs.fragments) |>.getD #[]) with
      | .ok output => pure output
      | .error message => throw message
    return seq #[l, .raw "\\(\\mathrel{:=}\\)", r]

private def formulaDisplay (glyphs : Json) (f : Formula) (path : String) : RenderM TeX := do
  record (traceFormula path f)
  match LeanPrintVerso.Generic.formulaView f with
  | .single (.math _) =>
    let tex ← match checkedMath (formulaMathTex glyphs f) with
      | .ok value => pure value
      | .error message => throw message
    return line <| cmd "PrintDisplay" #[.raw tex]
  | .single (.fallback _) | .splitEquation .. =>
    return row glyphs "" (← formulaInline glyphs f path false)

/-- A condition item begins with display-sized mathematics in the bullet's
paragraph. Non-math fragments retain the same typed fallback used elsewhere. -/
private def formulaItem (glyphs : Json) (f : Formula) (path : String) : RenderM TeX := do
  match LeanPrintVerso.Generic.formulaView f with
  | .single (.math _) =>
    let tex ← match checkedMath (formulaMathTex glyphs f) with
      | .ok value => pure value
      | .error message => throw message
    return seq #[.raw "\\(\\displaystyle ", .raw tex, .raw "\\)"]
  | .single (.fallback _) | .splitEquation .. =>
    return ← formulaInline glyphs f path false

private def joinedBindings (glyphs : Json) (bindings : Array PlannedBinding)
    (path : String) : RenderM TeX := do
  let mut values : Array TeX := #[]
  for i in [:bindings.size] do
    if i > 0 then
      values := values.push (if i + 1 == bindings.size then
        seq #[.raw (if bindings.size > 2 then ", " else " "), logicalLabel glyphs "and", .raw " "]
        else .raw ", ")
    values := values.push (← formulaInline glyphs bindings[i]!.formula s!"{path}/binding/{i}")
  return seq values

/-- TeX layout alternatives assembled from one traversal of the planned tree.
The scope pieces let an enclosing scope join adjacent introductions without
visiting the child again or recording its formula a second time. -/
private structure ScopePieces where
  /-- Sentence form used only after an enclosing introduction. -/
  inlineHead : TeX
  remainder : TeX
  leadingRemainder : TeX

private structure LetPieces where
  introduction : TeX
  body : TeX
  inlineBody : Option TeX := none
  continuedBody : Option TeX := none

private structure RenderedLogical where
  block : TeX
  oneLine : Option TeX := none
  /-- Starts in the current list paragraph, so the bullet shares its first line. -/
  item : Option TeX := none
  scope : Option ScopePieces := none
  /-- Heads and the first condition, without frames or a second formula traversal. -/
  leading : TeX := .empty
  /-- The same logical content after a host connective or an enclosing scope. -/
  continued : Option TeX := none
  letPieces : Option LetPieces := none

private def measured (candidate fitted expanded : TeX) (wrap : Bool := false) : TeX :=
  cmd (if wrap then "PrintWrapped" else "PrintMeasured") #[candidate, fitted, expanded]

private def inlineBox (options : Options) : TeX :=
  .raw (if options.wrapRows then "\\unhbox\\PrintInlineBox" else "\\usebox{\\PrintInlineBox}")

/-- A list item owns its marker on the first line. A tall but width-fitting
formula stays on that line; TeX then sizes the line from its actual box. -/
private def measuredItem (candidate fitted expanded : TeX) : TeX :=
  cmd "PrintMeasuredItem" #[candidate, fitted, expanded]

/-- Only generated English lead phrases change case; symbols and identifiers
remain literal, including operator names beginning with capital letters. -/
private def lowerEnglishHead (text : String) : String := Id.run do
  for (upper,lower) in [("For every","for every"),("For almost every","for almost every"),
      ("There exists","there exists"),("There exist","there exist"),
      ("At least one","at least one"),("The following","the following"),("If ","if ")] do
    if text.startsWith upper then return lower ++ (text.drop upper.length).toString
    let mathUpper := "\\text{" ++ upper
    if text.startsWith mathUpper then return "\\text{" ++ lower ++ (text.drop mathUpper.length).toString
  return text

private partial def continuedEnglish (tex : TeX) : TeX :=
  match tex with
  | .raw text => .raw (lowerEnglishHead text)
  | .command "PrintLogicLabel" opts args =>
    .command "PrintLogicLabel" opts (args.map fun t => .raw (if t.asString == "If" then "if" else lowerEnglishHead t.asString))
  | .seq children => Id.run do
    let mut result := children
    for i in [:children.size] do
      let value := children[i]!
      let changed := continuedEnglish value
      result := result.set! i changed
      let literal := value.asString
      if !(literal.isEmpty || literal == "\\(" || literal == "\\displaystyle ") then break
    return .seq result
  | other => other

private def continuedScopeLabel : String → String
  | "For every" => "for every"
  | "There exists" => "there exists"
  | "There exist" => "there exist"
  | "If" => "if"
  | label => label

/-- Rewrite only the root logical caption in the native TeX tree. No formula
text, reference, or nested quantifier is rewritten. -/
private partial def continuedGroupOpening : TeX → Option TeX
  | .command "PrintLogicLabel" opts args => do
    guard (args.size == 1)
    let label := args[0]!.asString
    let lower := continuedScopeLabel (lowerEnglishHead label)
    guard (lower != label)
    return .command "PrintLogicLabel" opts #[.raw lower]
  | .command "PrintLogicRow" opts args => do
    guard (args.size == 2)
    let label := args[0]!.asString
    let lower := continuedScopeLabel (lowerEnglishHead label)
    guard (lower != label)
    return seq #[.raw "\\PrintContinuedPending ", cmd "PrintLogicLabel" #[.raw lower],
      .raw (if label == "If" || label == "For every" || label == "There exists" || label == "There exist" then " " else ": "), args[1]!]
  | .command name opts args => do
    guard (["PrintWrapped", "PrintMeasured", "PrintMeasuredItem"].contains name)
    let mut changed := false
    let mut updated := #[]
    for arg in args do
      match continuedGroupOpening arg with
      | some value => changed := true; updated := updated.push value
      | none => updated := updated.push arg
    guard changed
    return .command name opts updated
  | .seq children => Id.run do
    for i in [:children.size] do
      if let some changed := continuedGroupOpening children[i]! then
        return some (.seq (children.set! i changed))
    return none
  | _ => none

/-- Attach clause punctuation to the final visible row, including every measured
alternative. A fitted row already contains its candidate's punctuation. -/
private partial def clauseComma (tex : TeX) : TeX :=
  match tex with
  | .seq children => Id.run do
    for i in (List.range children.size).reverse do
      if !(children[i]!.asString.trimAscii.toString.isEmpty) then
        return .seq (children.set! i (clauseComma children[i]!))
    return .raw ","
  | .environment name opts args children =>
    let body := clauseComma (.seq children)
    match body with
    | .seq values => .environment name opts args values
    | other => .environment name opts args #[other]
  | .command name opts args =>
    if ["PrintWrapped", "PrintMeasured", "PrintMeasuredItem"].contains name && args.size == 3 then
      .command name opts <| (args.set! 0 (seq #[args[0]!, .raw ","]))
        |>.set! 2 (clauseComma args[2]!)
    else if name == "PrintLogicRow" && args.size == 2 then
      .command name opts (args.set! 1 (clauseComma args[1]!))
    else if name == "PrintDisplay" && args.size == 1 then
      .command name opts (args.set! 0 (seq #[args[0]!, .raw ","]))
    else seq #[tex, .raw ","]
  | other => seq #[other, .raw ","]

private def inlineScopeHead (glyphs : Json) (label : String)
    (bindings : TeX) (continuation : String) (conditionList : Bool := false)
    (continued : Bool := false) (wrap : Bool := false) : TeX :=
  let space := if wrap then " " else "\\enspace "
  seq #[logicalLabel glyphs label, .raw space, bindings,
    if continuation.isEmpty then .empty else
      seq #[.raw ((if continued && conditionList then "," else "") ++ space),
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
    return ⟨block, some inline, some item, none, block, some (continuedEnglish inline), none⟩
  | .letBindings label bindings body =>
    record <| obj [("kind", toJson "let"), ("path", toJson path),
      ("label", toJson label), ("binderIds", toJson (bindings.map (·.id)))]
    let shown ← joinedBindings glyphs bindings path
    let renderedBody ← logical options glyphs body (path ++ "/body")
    let head := logicalRow glyphs label shown
    let pieces : LetPieces := match renderedBody.letPieces with
      | some inner => {inner with introduction := seq #[head,inner.introduction]}
      | none => {
          introduction := head
          body := renderedBody.block
          inlineBody := renderedBody.oneLine
          continuedBody := (renderedBody.continued.orElse fun _ => renderedBody.oneLine)}
    return {
      block := seq #[head, renderedBody.block]
      leading := seq #[head, renderedBody.leading]
      letPieces := some pieces}
  | .scope label assumptions bindings continuation body compactBody joinNextScope =>
    if assumptions && label == "If" then
      return ← logical options glyphs (.assumption label bindings
        (bindings.map fun b => .formula b.formula) continuation body) path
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
    let inlineHead := inlineScopeHead glyphs label shown continuation conditionList false options.wrapRows
    let printedBody ← logical options glyphs body (path ++ "/body")
    let row := logicalRow glyphs label (seq #[shown, ending])
    let leading := seq #[row, printedBody.leading]
    -- Reserve the actual lead before entering a frame; a fixed line count
    -- cannot protect nested introductions followed by a tall first condition.
    let head := seq #[line <| cmd "PrintScopeNeedspace" #[leading], row]
    let framed := seq #[head, .raw "\\PrintScopeKeepNext\n",
      .environment "PrintScope" #[] #[] #[printedBody.block]]
    let remainder := seq #[.raw "\\PrintScopeKeepNext\n",
      .environment "PrintScope" #[] #[] #[printedBody.block]]
    let continuedHead := inlineScopeHead glyphs (continuedScopeLabel label) shown continuation conditionList true options.wrapRows
    let pieces : ScopePieces := ⟨continuedHead, remainder, printedBody.leading⟩
    if options.compactRows && (compactBody || (options.wrapRows && !assumptions)) && !bindings.isEmpty then
      if let some inline := printedBody.oneLine then
        let compactHead := if options.wrapRows && conditionList && continuation == "such that" then
            inlineScopeHead glyphs label shown continuation false false true
          else inlineHead
        let compactContinuedHead := if options.wrapRows && conditionList && continuation == "such that" then
            inlineScopeHead glyphs (continuedScopeLabel label) shown continuation false true true
          else continuedHead
        let separator := if options.wrapRows then
            if continuation.isEmpty then ", " else " "
          else if continuation.isEmpty then ",\\quad " else "\\quad "
        let tail := if options.wrapRows then printedBody.continued.getD inline else inline
        let compact := seq #[compactHead, .raw separator, tail]
        let continued := seq #[compactContinuedHead, .raw separator, tail]
        let fitted := logicalRow glyphs "" (inlineBox options)
        return {
          block := measured compact fitted framed options.wrapRows,
          oneLine := if options.wrapRows && assumptions then none else some compact,
          scope := some pieces,
          leading := measured compact fitted leading options.wrapRows,
          continued := if assumptions then none else some continued}
    if options.compactRows && joinNextScope then
      if let some child := printedBody.scope then
        -- A joined introduction is still two clauses. Keep their boundary
        -- visible when physical width permits the one-line alternative.
        let separator := if continuation.isEmpty then ";\\enspace " else "\\enspace "
        let candidate := seq #[inlineHead, .raw separator, child.inlineHead]
        let fitted := seq #[logicalRow glyphs "" (inlineBox options), child.remainder]
        let expanded := seq #[head, .raw "\\PrintScopeKeepNext\n", printedBody.block]
        let fittedLead := seq #[logicalRow glyphs "" (inlineBox options),
          child.leadingRemainder]
        return ⟨measured candidate fitted expanded options.wrapRows, none, none, some pieces,
          measured candidate fittedLead leading options.wrapRows, none, none⟩
    return {block := framed, scope := some pieces, leading}
  | .assumption label bindings premises continuation body =>
    if premises.size != bindings.size then
      throw "Planned assumption premise/binding count mismatch"
    record <| obj [("kind", toJson "assumption"), ("path", toJson path),
      ("label", toJson label), ("continuation", toJson continuation),
      ("binderIds", toJson (bindings.map (·.id)))]
    let mut rendered : Array TeX := #[]
    let mut premiseInline : Option TeX := none
    let mut premiseLead : Option TeX := none
    for i in [:premises.size] do
      if premises.size > 1 then rendered := rendered.push (.raw "\\item ")
      let item ← logical options glyphs premises[i]! s!"{path}/premise/{i}"
      if i == 0 then premiseLead := some item.leading
      if premises.size == 1 then premiseInline := item.oneLine
      -- A condition's list marker belongs to its first visible line. Atomic
      -- premises provide a measured item form for exactly this context.
      rendered := rendered.push (if premises.size > 1 then item.item.getD item.block else item.block)
    let renderedPremises := if premises.size > 1 then
      TeX.environment "PrintConditions" #[] #[] rendered else seq rendered
    let continuation := if continuation.isEmpty then "then" else lowerEnglishHead continuation
    let ending := seq #[logicalLabel glyphs continuation, .raw " "]
    let renderedBody ← logical options glyphs body (path ++ "/body")
    let firstPremise := premiseLead.getD (seq #[ending, renderedBody.leading])
    let firstPremise := if premises.size > 1 then
        TeX.environment "PrintConditions" #[] #[] #[.raw "\\item ", firstPremise]
      else firstPremise
    let leading := seq #[logicalRow glyphs label .empty, firstPremise]
    let continuedPremises := (continuedGroupOpening renderedPremises).getD
      (continuedEnglish renderedPremises)
    let expandedHead := seq #[logicalRow glyphs label .empty, clauseComma continuedPremises]
    let assumptionHead := match premiseInline with
      | some premise =>
        let candidate := seq #[logicalLabel glyphs label, .raw " ", continuedEnglish premise, .raw ","]
        measured candidate (logicalRow glyphs "" (inlineBox options)) expandedHead options.wrapRows
      | none => expandedHead
    let following (block : TeX) (inline : Option TeX) : TeX :=
      let expanded := seq #[ending, (continuedGroupOpening block).getD (continuedEnglish block)]
      match inline with
      | none => expanded
      | some body => measured (seq #[ending, body])
          (logicalRow glyphs "" (inlineBox options)) expanded options.wrapRows
    let expanded := seq #[line <| cmd "PrintScopeNeedspace" #[leading], assumptionHead,
      .raw "\\PrintScopeKeepNext\n",
      .environment "PrintScope" #[] #[]
        #[match renderedBody.letPieces with
          | some pieces => seq #[pieces.introduction, following pieces.body pieces.continuedBody]
          | none => following renderedBody.block renderedBody.continued]]
    if options.compactRows && premises.size == 1 then
      if let (some premise, some conclusion) := (premiseInline, renderedBody.oneLine) then
        let candidate := seq #[logicalLabel glyphs label, .raw "\\enspace ", continuedEnglish premise,
          .raw ",\\enspace ",
          if continuation.isEmpty then .empty else
            seq #[logicalLabel glyphs continuation, .raw "\\enspace "],
          renderedBody.continued.getD (continuedEnglish conclusion)]
        let fitted := logicalRow glyphs "" (inlineBox options)
        return {
          block := measured candidate fitted expanded options.wrapRows,
          oneLine := some candidate,
          continued := some (continuedEnglish candidate),
          leading := measured candidate fitted leading options.wrapRows}
    return {block := expanded, leading}
  | .group role label children =>
    if children.isEmpty then throw "Empty planned logical group"
    record <| obj [("kind", toJson "group"), ("path", toJson path),
      ("role", toJson role.wireName), ("label", toJson label)]
    let env := if role == .sequence then "PrintConditions" else "enumerate"
    let mut items : Array TeX := #[]
    let mut inlineChildren : Array TeX := #[]
    let mut firstLead := TeX.empty
    for i in [:children.size] do
      if role == .sequence && i > 0 && (match children[i - 1]!, children[i]! with
          | .formula _, .formula _ => false | _, _ => true) then
        items := items.push (.raw "\\PrintConditionGap\n")
      items := items.push (.raw "\\item ")
      let child ← logical options glyphs children[i]! s!"{path}/child/{i}"
      if i == 0 then firstLead := child.leading
      if let some inline := child.oneLine then inlineChildren := inlineChildren.push inline
      items := items.push (child.item.getD child.block)
    let heading := if label.isEmpty then TeX.empty else
      seq #[logicalRow glyphs label .empty, .raw "\\PrintKeepNext\n"]
    let expanded := seq #[heading, .environment env #[] #[] items]
    let leading := seq #[heading, .environment env #[] #[] #[.raw "\\item ", firstLead]]
    -- Only atomic conditions share a sentence. A connective replaces its native
    -- boilerplate heading; authored labels and scoped alternatives keep the list.
    let paragraphRole := match role with
      | .sequence => label.isEmpty || label == "The following hold"
      | .equivalence => children.size == 2 && (label.isEmpty || label == "Equivalent conditions" || label == "The following are equivalent conditions")
      | .alternatives => false
    if options.compactRows && options.wrapRows && paragraphRole &&
        children.all (fun child => match child with | .formula _ => true | _ => false) &&
        inlineChildren.size == children.size then
      let mut parts : Array TeX := #[]
      for i in [:inlineChildren.size] do
        if i > 0 then
          parts := parts.push <| .raw <| if role == .equivalence then " if and only if "
            else if i + 1 == inlineChildren.size then (if inlineChildren.size > 2 then ", and " else " and ") else ", "
        parts := parts.push (if i == 0 then inlineChildren[i]! else continuedEnglish inlineChildren[i]!)
      let candidate := seq parts
      let fitted := logicalRow glyphs "" (inlineBox options)
      return {
        block := measured candidate fitted expanded true,
        oneLine := some candidate,
        leading := measured candidate fitted leading true,
        continued := some (continuedEnglish candidate)}
    return {block := expanded, leading}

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
        let fitted := line <| cmd "PrintFieldInline" #[inlineBox options]
        measured candidate fitted expanded options.wrapRows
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
  if value.original.kind != .literal then
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
  if let some lead := value.introduction.lead then
    output := output.push (← formulaDisplay glyphs lead (path ++ "/introduction/lead"))
  match value.original.kind with
  | .literal =>
    if !value.introduction.label.isEmpty then
      output := output.push (row glyphs value.introduction.label .empty)
    if let some written := value.original.writtenAs then
      output := output.push (← formulaDisplay glyphs written (path ++ "/writtenAs"))
    if let some source := value.original.source then
      output := output.push <| .environment "quote" #[] #[]
        #[.raw "\\ttfamily ", escapedText glyphs source.text]
  | .theorem =>
    let rendered ← logical options glyphs value.displayBody (path ++ "/displayBody")
    let statement : TeX := .environment "PrintStatement" #[] #[] #[rendered.block]
    let paragraph := rendered.oneLine.map fun candidate =>
      measured candidate (inlineBox {options with wrapRows := true}) statement true
    let continued := rendered.continued.orElse fun _ => rendered.oneLine
    let continuedBlock := match value.displayBody with
      | .group .. | .assumption .. => continuedGroupOpening rendered.block
      | .scope label assumptions _ continuation .. =>
          if assumptions && label == "If" then continuedGroupOpening rendered.block
          else rendered.scope.map fun pieces =>
            seq #[pieces.inlineHead, .raw (if continuation.isEmpty then ", " else " "), pieces.remainder]
      | _ => none
    let continuedParagraph := continued.map fun candidate =>
      measured candidate (inlineBox {options with wrapRows := true}) (continuedBlock.getD statement) true
    modify fun state => {state with
      statements := state.statements.push
        {occurrenceKey := key, block := statement, paragraph, continuedParagraph, continuedBlock,
         letIntroductions := rendered.letPieces.map (·.introduction),
         afterLetBlock := rendered.letPieces.map (·.body),
         afterLetParagraph := rendered.letPieces.bind (·.inlineBody),
         afterLetContinued := rendered.letPieces.bind (·.continuedBody)}}
    output := output.push <| if value.introduction.label.isEmpty then statement else
      line <| cmd "PrintWithMarginLabel"
        #[escapedText glyphs value.introduction.label, statement]
  | .definition =>
    let rendered ← logical options glyphs value.displayBody (path ++ "/displayBody")
    let label := if attachmentCaption.isSome && value.original.relationship.isSome then
      "Coercions" else attachmentCaption.getD value.introduction.label
    output := output.push <| if label.isEmpty then rendered.block else
      line <| cmd "PrintWithMarginLabel"
        #[escapedText glyphs label, rendered.block]
  | .«inductive» =>
    let mut constructors := #[]
    for i in [:value.fields.size] do
      let constructor := value.fields[i]!
      let body ← logical options glyphs constructor.body s!"{path}/constructor/{i}/body"
      -- Begin the item's visible paragraph before any block or measurement box.
      constructors := constructors.push <| seq #[.raw "\\item ",
        cmd "textsf" #[Prose.identifier constructor.presentation.caption], .raw "\\quad ",
        body.oneLine.getD body.block, .raw "\\par\n"]
    output := output.push <| .environment "enumerate" #[] #[] constructors
  | .structure =>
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
    let withHeadings (rendered : TeX) : TeX :=
      if pending.isEmpty then rendered else
        line <| cmd "KeepSectionFirst" #[seq pending, rendered]
    match items[i]! with
    | .declaration value =>
      let state ← get
      let number := state.headings + 1
      modify fun state => {state with declarations := state.declarations + 1, headings := number}
      -- A requested page break belongs before the section title too.
      if value.original.newPage && state.declarations > 0 then
        output := output.push (.raw "\\clearpage\n")
      let rendered ← declaration options glyphs value number (path ++ "/declaration") grouped
      output := output.push (withHeadings rendered)
      pending := #[]
    | .attachedDeclarations owner attachments =>
      let state ← get
      let number := state.headings + 1
      modify fun state => {state with declarations := state.declarations + 1, headings := number}
      if owner.original.newPage && state.declarations > 0 then output := output.push (.raw "\\clearpage\n")
      let principal ← declaration options glyphs owner number (path ++ "/owner/declaration")
      output := output.push (withHeadings principal)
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
      output := output.push (withHeadings rendered)
      pending := #[]
    | .formula formula =>
      let rendered ← formulaDisplay glyphs formula (path ++ "/expr")
      output := output.push (withHeadings rendered)
      pending := #[]
    | .literal source =>
      let rendered := TeX.environment "quote" #[] #[]
        #[.raw "\\ttfamily ", escapedText glyphs source.text]
      output := output.push (withHeadings rendered)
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
fonts, geometry, running header or document environment is installed here.
Opaque generated code operands reserve at most a third of the available math
width, less delimiter spacing; hosts can override `PrintMathCodeWidth`. -/
def defaultStyle : String := r###"\definecolor{ink}{HTML}{34343A}
\definecolor{muted}{HTML}{696970}
\definecolor{rule}{HTML}{D6D6DC}
\definecolor{leanname}{HTML}{1765A3}
\newlength{\PrintRowSep}
\setlength{\PrintRowSep}{3pt}
% A code operand may occur inside an indivisible fraction or delimiter pair.
% Two opaque operands each get at most a third of the available math width;
% the remaining third accommodates operators, labels and enclosing delimiters.
\newsavebox{\PrintCodeBox}
\providecommand{\PrintMathCodeWidth}{\dimexpr(\linewidth-\mathindent)/3-1em\relax}
\newcommand{\PrintMathCode}[1]{\text{\begingroup
  \sbox{\PrintCodeBox}{\texttt{#1}}%
  \ifdim\wd\PrintCodeBox>\PrintMathCodeWidth
    \parbox[c]{\PrintMathCodeWidth}{\raggedright\ttfamily #1}%
  \else\usebox{\PrintCodeBox}\fi\endgroup}}
\newsavebox{\PrintInlineBox}
% TeX makes the physical choice after measuring the actual font and line width.
% A tall formula keeps its expanded layout even when its width would fit.
\newcommand{\PrintMeasured}[3]{\sbox{\PrintInlineBox}{#1}%
  \ifdim\wd\PrintInlineBox<\linewidth
    \ifdim\dimexpr\ht\PrintInlineBox+\dp\PrintInlineBox\relax<2\baselineskip #2\else #3\fi
  \else #3\fi}
% Unbox ordinary inline material so TeX can break at spaces/math penalties.
% Keep the same height guard as the measured one-line alternative.
\newcommand{\PrintWrapped}[3]{\sbox{\PrintInlineBox}{#1}%
  \ifdim\dimexpr\ht\PrintInlineBox+\dp\PrintInlineBox\relax<2\baselineskip #2\else #3\fi}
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
% Component rows own their spacing; the host's prose parskip stays outside.
\newcommand{\KeepBlock}[2]{\par\begingroup\setlength{\parskip}{0pt}\setbox\PrintMeasureBox=\vbox{\hsize=\linewidth\let\KeepIfFits\PrintUnboxed #2\par}\ifdim\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox\relax<#1\textheight\Needspace{\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox+6pt\relax}\fi #2\par\endgroup}
\newcommand{\KeepIfFits}[1]{\KeepBlock{0.70}{#1}}
% Keep a section title with its first block when both fit on one page.
% Oversized first blocks start on a fresh page and may then split naturally.
\newsavebox{\PrintSectionMeasureBox}
\newcommand{\KeepSectionFirst}[2]{\par\begingroup
  \setlength{\parskip}{0pt}%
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
\newcommand{\PrintContinuedPending}{\ifx\PrintPendingMargin\empty\else\PrintPendingMargin\let\PrintPendingMargin\empty\fi}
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
\newsavebox{\PrintScopeLeadBox}
\newif\ifPrintScopeKeepHeads
\PrintScopeKeepHeadstrue
\newcommand{\PrintScopeKeepNext}{\ifPrintScopeKeepHeads\PrintKeepNext\fi}
\makeatletter
\newcommand{\PrintScopeNeedspace}[1]{\if@inlabel\else\ifnum\PrintScopeDepth=0
  \PrintScopeKeepHeadstrue
  \setbox\PrintScopeLeadBox=\vbox{\hsize=\dimexpr\linewidth-6.7pt\relax\linewidth=\hsize #1\par}%
  \ifdim\dimexpr\ht\PrintScopeLeadBox+\dp\PrintScopeLeadBox+6pt\relax<\textheight
    \Needspace{\dimexpr\ht\PrintScopeLeadBox+\dp\PrintScopeLeadBox+6pt\relax}%
  \else\PrintScopeKeepHeadsfalse\fi\fi\fi}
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
  \PrintScopeKeepNext
}{\PrintCloseScope}
\newenvironment{PrintStatement}{\par\setlength{\parskip}{0pt}\addvspace{5pt}}{\par\addvspace{3pt}}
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
    body, trace := state.trace, statements := state.statements
    nextDeclarationOffset := state.declarations
    nextHeadingOffset := state.headings
    nextSectionOffset := state.sections }

def render (document : PlannedDocument) (options : Options := {}) : Except String Verso.Output.TeX :=
  renderWithTrace document options |>.map (·.body)

end LeanPrintVerso.TeXBody
