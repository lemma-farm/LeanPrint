import LeanPrint.Core.Plan
import LeanPrintVerso.Generic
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
  nextSectionOffset : Nat := 0

def Result.asString (result : Result) : String := result.body.asString

/-- Host policy for independently rendered fragments. A nonempty namespace
uses host selection identities for anchors (structural occurrences for blocks
without a selection identity). Offsets count declarations/sections already
emitted by the host. Defaults preserve the complete-document rendering. -/
structure Options where
  anchorNamespace : String := ""
  declarationOffset : Nat := 0
  sectionOffset : Nat := 0
  deriving Inhabited

private structure RenderState where
  declarations : Nat := 0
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

private def escapedChar (glyphs : Json) (char : Char) : String :=
  let s := String.singleton char
  if let .ok replacement := glyphs.getObjValAs? String s then replacement else
  match char with
  | '\\' => "\\textbackslash{}"
  | '&' => "\\&"
  | '<' => "\\textless{}"
  | '>' => "\\textgreater{}"
  | '%' => "\\%"
  | '$' => "\\$"
  | '#' => "\\#"
  | '_' => "\\_"
  | '{' => "\\{"
  | '}' => "\\}"
  | '~' => "\\textasciitilde{}"
  | '^' => "\\textasciicircum{}"
  | _ => s

/-- Escape host text using the plan's declared glyph substitutions. -/
def escapedText (glyphs : Json) (value : String) : TeX :=
  .raw <| String.join (value.toList.map (escapedChar glyphs))

/-- Prose stays text unless the author explicitly delimited code or TeX math. -/
private partial def takeDelimited (closing : List Char) (chars : List Char)
    (acc : List Char := []) : Option (String × List Char) :=
  if closing.isPrefixOf chars then
    some (String.ofList acc.reverse, chars.drop closing.length)
  else
    match chars with
    | [] => none
    | '\\' :: next :: rest => takeDelimited closing rest (next :: '\\' :: acc)
    | char :: rest => takeDelimited closing rest (char :: acc)

private partial def takeSingleMath (chars : List Char)
    (acc : List Char := []) : Option (String × List Char) :=
  match chars with
  | '$' :: '$' :: _ => none
  | '$' :: rest => some (String.ofList acc.reverse, rest)
  | '\\' :: next :: rest => takeSingleMath rest (next :: '\\' :: acc)
  | char :: rest => takeSingleMath rest (char :: acc)
  | [] => none

private partial def prose (glyphs : Json) (value : String) : TeX :=
  go value.toList [] #[]
where
  flush (plain : List Char) (output : Array TeX) : Array TeX :=
    if plain.isEmpty then output else output.push (escapedText glyphs (String.ofList plain.reverse))
  go (chars : List Char) (plain : List Char) (output : Array TeX) : TeX :=
    match chars with
    | [] => .seq (flush plain output)
    | '\\' :: '$' :: rest => go rest ('$' :: '\\' :: plain) output
    | '`' :: rest =>
      match takeDelimited ['`'] rest with
      | some (code, tail) =>
        let codeNode := .command "texttt" #[] #[escapedText (Json.mkObj []) code]
        go tail [] ((flush plain output).push codeNode)
      | none => go rest ('`' :: plain) output
    | '$' :: '$' :: rest =>
      match takeDelimited ['$', '$'] rest with
      | some (math, tail) =>
        go tail [] ((flush plain output).push (.raw ("$$" ++ math ++ "$$")))
      | none => go rest ('$' :: '$' :: plain) output
    | '$' :: rest =>
      match takeSingleMath rest with
      | some (math, tail) =>
        go tail [] ((flush plain output).push (.raw ("$" ++ math ++ "$")))
      | none => go rest ('$' :: plain) output
    | char :: rest => go rest (char :: plain) output

private def cmd (name : String) (args : Array TeX) : TeX :=
  .command name #[] args

private def seq (values : Array TeX) : TeX := .seq values

private def line (value : TeX) : TeX := seq #[value, .raw "\n"]

private def row (glyphs : Json) (label : String) (contents : TeX) : TeX :=
  line <| cmd "PrintRow" #[escapedText glyphs label, contents]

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

private def part (_glyphs : Json) : LeanPrintVerso.Generic.PartView → Except String TeX
  | .math tex => do
    let tex ← checkedMath tex
    return seq #[.raw "\\(", .raw tex, .raw "\\)"]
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
    return line <| cmd "PrintDisplay" #[.raw tex]
  | .single (.fallback _) | .splitEquation .. =>
    return row glyphs "" (← formulaInline glyphs f path false)

private def joinedBindings (glyphs : Json) (bindings : Array PlannedBinding)
    (path : String) : RenderM TeX := do
  let mut values : Array TeX := #[]
  for i in [:bindings.size] do
    if i > 0 then values := values.push (.raw ";\\quad ")
    values := values.push (← formulaInline glyphs bindings[i]!.formula s!"{path}/binding/{i}")
  return seq values

private partial def logical (glyphs : Json) (node : PlannedLogical)
    (path : String) : RenderM TeX := do
  match node with
  | .formula f =>
    let rendered ← formulaDisplay glyphs f (path ++ "/expr")
    return if f.equation.isSome then rendered else row glyphs "" rendered
  | .letBindings label bindings body =>
    record <| obj [("kind", toJson "let"), ("path", toJson path),
      ("label", toJson label), ("binderIds", toJson (bindings.map (·.id)))]
    let shown ← joinedBindings glyphs bindings path
    return seq #[row glyphs label shown, ← logical glyphs body (path ++ "/body")]
  | .scope label _ bindings continuation body compactBody joinNextScope =>
    record <| obj [("kind", toJson "scope"), ("path", toJson path),
      ("label", toJson label), ("continuation", toJson continuation),
      ("binderIds", toJson (bindings.map (·.id)))]
    let shown ← joinedBindings glyphs bindings path
    let ending := if continuation.isEmpty then TeX.empty else
      -- The chosen continuation is a separate phrase. A break before it
      -- keeps deeply nested existential rows within the current line width.
      seq #[.raw "\\allowbreak\\enspace ", escapedText glyphs continuation]
    -- Keep the visible introduction with the first line of its scope. TeX's
    -- \nobreak alone cannot prevent mdframed from starting on the next page.
    let head := seq #[.raw "\\PrintScopeNeedspace\n",
      row glyphs label (seq #[shown, ending])]
    let printedBody ← logical glyphs body (path ++ "/body")
    let framed := seq #[head, .raw "\\nobreak\n",
      .environment "PrintScope" #[] #[] #[printedBody]]
    if compactBody && !bindings.isEmpty then
      if let .formula f := body then
        let compactFormula ← formulaInline glyphs f (path ++ "/body/expr") false
        let compact := seq #[escapedText glyphs label, .raw "\\enspace ", shown,
          ending, .raw ":\\quad ", compactFormula]
        return line <| cmd "PrintCompact" #[compact, framed]
    if joinNextScope then
      if let .scope .. := body then
        return seq #[head, .raw "\\nobreak\n", printedBody]
    return framed
  | .assumption label bindings premises continuation body =>
    if premises.size != bindings.size then
      throw "Planned assumption premise/binding count mismatch"
    record <| obj [("kind", toJson "assumption"), ("path", toJson path),
      ("label", toJson label), ("continuation", toJson continuation),
      ("binderIds", toJson (bindings.map (·.id)))]
    let mut rendered : Array TeX := #[]
    for i in [:premises.size] do
      if premises.size > 1 then rendered := rendered.push (.raw "\\item ")
      rendered := rendered.push
        (← logical glyphs premises[i]! s!"{path}/premise/{i}")
    let renderedPremises := if premises.size > 1 then
      TeX.environment "PrintConditions" #[] #[] rendered else seq rendered
    let ending := if continuation.isEmpty then TeX.empty else
      row glyphs continuation .empty
    return seq #[.raw "\\PrintScopeNeedspace\n", row glyphs label .empty,
      .raw "\\nobreak\n",
      .environment "PrintScope" #[] #[]
        #[renderedPremises, ending, ← logical glyphs body (path ++ "/body")]]
  | .group role label children =>
    if children.isEmpty then throw "Empty planned logical group"
    record <| obj [("kind", toJson "group"), ("path", toJson path),
      ("role", toJson role.wireName), ("label", toJson label)]
    let env := if role == .sequence then "PrintConditions" else "enumerate"
    let mut items : Array TeX := #[]
    for i in [:children.size] do
      items := items.push (.raw "\\item ")
      items := items.push (← logical glyphs children[i]! s!"{path}/child/{i}")
    return seq #[(if label.isEmpty then .empty else row glyphs label .empty),
      .environment env #[] #[] items]

private def contextRows (glyphs : Json) (rows : Array ContextRow)
    (path : String) : RenderM TeX := do
  let mut output : Array TeX := #[]
  for i in [:rows.size] do
    output := output.push <| row glyphs rows[i]!.label
      (← joinedBindings glyphs rows[i]!.bindings s!"{path}/{i}")
  return seq output

private def field (glyphs : Json) (value : PlannedField)
    (path : String) : RenderM TeX := do
  record <| obj [("kind", toJson "field"), ("path", toJson path),
    ("id", toJson value.original.id)]
  let heading := line <| cmd "PrintFieldCaption" #[escapedText glyphs value.original.name]
  let comment := if value.original.doc.isEmpty then TeX.empty else
    line <| cmd "PrintComment" #[prose glyphs value.original.doc]
  let body ← logical glyphs value.body (path ++ "/body")
  return line <| cmd "KeepIfFits" #[seq #[heading, comment, body]]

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
    (number : Nat) (path : String) : RenderM TeX := do
  let key := value.occurrenceKey
  let anchor := declarationAnchor value options
  if (← get).declarationAnchors.contains anchor then
    throw s!"Duplicate declaration anchor: {anchor}; use distinct host selection identities or namespaces"
  modify fun state => { state with declarationAnchors := state.declarationAnchors.insert anchor }
  record <| obj [("kind", toJson "declaration"), ("path", toJson path),
    ("id", toJson value.original.id), ("occurrenceKey", toJson key)]
  let numberText := if number < 10 then "0" ++ toString number else toString number
  let mut output : Array TeX := #[
    line <| cmd "PrintHeading" #[.raw numberText, escapedText glyphs value.original.title],
    line <| anchorLabel (declarationLabel value options) options]
  if !value.original.doc.isEmpty then
    output := output.push <| line <| cmd "PrintComment" #[prose glyphs value.original.doc]
  output := output.push <| line <| cmd "PrintIdentity"
    #[.raw "Lean", cmd "textcolor" #[.raw "leanname",
      cmd "textsf" #[escapedText glyphs (shortName value.original.id)]]]
  if let some signature := value.original.signature then
    output := output.push <| line <| cmd "PrintIdentity"
      #[.raw "Notation", ← formulaInline glyphs signature (path ++ "/signature")]
  output := output.push (.raw "\\smallskip\n")
  match value.original.kind with
  | .literal =>
    if let some written := value.original.writtenAs then
      output := output.push (← formulaDisplay glyphs written (path ++ "/writtenAs"))
    if let some source := value.original.source then
      output := output.push <| .environment "quote" #[] #[]
        #[.raw "\\ttfamily ", escapedText glyphs source.text]
  | .theorem =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    output := output.push <| .environment "PrintStatement" #[] #[]
      #[← logical glyphs value.displayBody (path ++ "/displayBody")]
  | .definition =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    if !value.definitionLabel.isEmpty then
      if let some definition := value.original.definition then
        output := output.push (← formulaDisplay glyphs definition.lhs (path ++ "/lhs"))
      output := output.push (row glyphs value.definitionLabel .empty)
    output := output.push (← logical glyphs value.displayBody (path ++ "/displayBody"))
  | .structure =>
    output := output.push (← contextRows glyphs value.contextRows (path ++ "/context"))
    for i in [:value.parents.size] do
      let parent := value.parents[i]!
      let mut body := #[row glyphs "Extends"
        (← formulaInline glyphs parent.original.type s!"{path}/parent/{i}/type")]
      if let some components := parent.original.components then
        body := body.push <| row glyphs "with fields"
          (← formulaInline glyphs components s!"{path}/parent/{i}/components")
      body := body.push <| line <| cmd "PrintInheritedLabel" #[escapedText glyphs "Inherited fields"]
      for j in [:parent.fields.size] do
        body := body.push (← field glyphs parent.fields[j]! s!"{path}/parent/{i}/field/{j}")
      output := output.push <| .environment "PrintInheritance" #[] #[] body
    if !value.fields.isEmpty then
      output := output.push <| line <| cmd "PrintInheritedLabel"
        #[escapedText glyphs value.fieldsLabel]
      for i in [:value.fields.size] do
        output := output.push (← field glyphs value.fields[i]! s!"{path}/field/{i}")
  output := output.push <| anchorLabel (declarationEndLabel value options) options
  return line <| cmd "KeepIfFits" #[seq output]

private partial def blocks (options : Options) (glyphs : Json) (items : Array PlannedBlock)
    (basePath : String) (leadingHeadings : Array TeX := #[]) : RenderM TeX := do
  let mut output : Array TeX := #[]
  let mut pending := leadingHeadings
  for i in [:items.size] do
    let path := s!"{basePath}/{i}"
    match items[i]! with
    | .declaration value =>
      let state ← get
      let number := state.declarations + 1
      modify fun state => {state with declarations := number}
      -- A requested page break belongs before the section title too.
      if value.original.newPage && number > 1 then
        output := output.push (.raw "\\clearpage\n")
      let rendered ← declaration options glyphs value number (path ++ "/declaration")
      if pending.isEmpty then
        output := output.push rendered
      else
        output := output.push <| line <| cmd "KeepSectionFirst" #[seq pending, rendered]
        pending := #[]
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
    #1#2%
  \else
    \clearpage
    #1{\let\KeepIfFits\PrintUnboxed #2}%
  \fi\par\endgroup}
\newcommand{\PrintHeading}[2]{\par\Needspace{6\baselineskip}\addvspace{11pt}\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{12}{15}\selectfont\bfseries #2\par}\nobreak\vspace{3pt}}
\newcommand{\PrintSection}[2]{\par\Needspace{8\baselineskip}\addvspace{20pt}\noindent\llap{\small\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{15}{18}\selectfont\sffamily\bfseries #2\par}\nobreak\vspace{5pt}{\color{rule}\hrule}\nobreak\vspace{5pt}}
\newcommand{\PrintIdentity}[2]{\par\nobreak\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\small #2}\par\nobreak}
\newcommand{\PrintComment}[1]{{\small\color{muted}#1\par}\nobreak\vspace{4pt}}
% Row bodies remain ordinary paragraphs so long exact source can cross pages.
\newcommand{\PrintRow}[2]{\par\addvspace{3pt}\nointerlineskip\noindent\llap{\parbox[t]{25mm}{\raggedleft\sffamily\footnotesize\color{muted}\strut #1}\hspace{5mm}}\begingroup\raggedright #2\par\endgroup\par}
% An explicit document asset may provide its own PrintDisplay.
\providecommand{\PrintDisplay}[1]{\begingroup\setbox0=\hbox{$\displaystyle #1$}\ifdim\wd0>\dimexpr\linewidth-\mathindent\relax\setlength{\abovedisplayskip}{0pt}\setlength{\belowdisplayskip}{0pt}\setlength{\abovedisplayshortskip}{0pt}\setlength{\belowdisplayshortskip}{0pt}\begin{dmath*}[indentstep=1.5em,compact]#1\end{dmath*}\else\par\noindent\hspace*{\mathindent}\(\displaystyle #1\)\par\fi\endgroup}
\newcommand{\PrintFieldCaption}[1]{\par\addvspace{7pt}\noindent{\small\color{leanname}\mdseries\sffamily #1\par}\nobreak}
\newcommand{\PrintInheritedLabel}[1]{\par\addvspace{5pt}\noindent{\footnotesize\sffamily\color{muted}#1}\par\nobreak}
\newsavebox{\PrintCompactBox}
\newcommand{\PrintCompact}[2]{\sbox{\PrintCompactBox}{#1}\ifdim\wd\PrintCompactBox<\linewidth\ifdim\dimexpr\ht\PrintCompactBox+\dp\PrintCompactBox\relax>2\baselineskip #2\else\PrintRow{}{\usebox{\PrintCompactBox}}\fi\else #2\fi}
\setlistdepth{32}
\newmdenv[leftline=true,rightline=false,topline=false,bottomline=false,linecolor=rule,linewidth=.7pt,innerleftmargin=6pt,innerrightmargin=0pt,innertopmargin=0pt,innerbottommargin=0pt,skipabove=0pt,skipbelow=0pt]{PrintScopeFrame}
\newcount\PrintScopeDepth
\newcommand{\PrintScopeNeedspace}{\ifnum\PrintScopeDepth=0\Needspace{4\baselineskip}\fi}
% Only the outer scope needs a breakable frame; nested scopes use lists.
\newenvironment{PrintScope}{%
  \ifnum\PrintScopeDepth>0
    \def\PrintCloseScope{\end{list}}%
    \begin{list}{}{\setlength{\leftmargin}{6.7pt}\setlength{\rightmargin}{0pt}\setlength{\topsep}{0pt}\setlength{\partopsep}{0pt}\setlength{\parsep}{0pt}\setlength{\itemsep}{0pt}}\item\relax
  \else
    \def\PrintCloseScope{\end{PrintScopeFrame}}%
    \begin{PrintScopeFrame}%
  \fi\advance\PrintScopeDepth by 1\relax
}{\PrintCloseScope}
\newmdenv[backgroundcolor=rule!18,linecolor=rule,linewidth=.4pt,roundcorner=3pt,innerleftmargin=8pt,innerrightmargin=8pt,innertopmargin=6pt,innerbottommargin=7pt,skipabove=7pt,skipbelow=6pt]{PrintInheritance}
\newenvironment{PrintStatement}{\par\addvspace{5pt}}{\par\addvspace{3pt}}
\newenvironment{PrintConditions}{\begin{list}{\textcolor{muted}{\scriptsize$\bullet$}}{\setlength{\leftmargin}{9pt}\setlength{\labelwidth}{4pt}\setlength{\labelsep}{5pt}\setlength{\topsep}{0pt}\setlength{\itemsep}{0pt}}}{\end{list}}
"###

/-- Project an already planned document to embeddable native Verso TeX.
The host includes `document.assets.texPreamble` and the component style in its
preamble, and inserts `body` inside its own document environment. -/
def renderWithTrace (document : PlannedDocument) (options : Options := {}) : Except String Result := do
  let .obj _ := document.assets.glyphs | throw "Invalid glyph asset map"
  validatePlannedDocument document
  let (body, state) ← (blocks options document.assets.glyphs document.blocks "block").run {
    declarations := options.declarationOffset, sections := options.sectionOffset }
  return {
    body, trace := state.trace
    nextDeclarationOffset := state.declarations
    nextSectionOffset := state.sections }

def render (document : PlannedDocument) (options : Options := {}) : Except String Verso.Output.TeX :=
  renderWithTrace document options |>.map (·.body)

end LeanPrintVerso.TeXBody
