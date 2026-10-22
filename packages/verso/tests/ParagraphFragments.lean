import LeanPrint.Compiler
import LeanPrint.Presentation
import LeanPrintVerso.TeXBody

/-! Paragraph alternatives retain the checked logical tree and its trace. These
tests exercise the public statement-fragment boundary, not TeX string rewriting. -/

open Lean Elab Command Term LeanPrint.Core LeanPrintVerso.TeXBody Verso.Output

private def require (condition : Bool) (message : String) : Except String Unit :=
  if condition then pure () else throw message

private def onlyStatement (result : Result) : Except String StatementFragment := do
  let #[statement] := result.statements
    | throw "Expected exactly one theorem fragment"
  return statement

private def paragraph (statement : StatementFragment) : Except String TeX :=
  match statement.paragraph with
  | some value => pure value
  | none => throw "Missing paragraph alternative"

private def paragraphCandidate (statement : StatementFragment) : Except String String := do
  let .command "PrintWrapped" _ args ← paragraph statement
    | throw "Paragraph bypassed native height measurement"
  return args[0]!.asString

private def checkedRender (document : Document)
    (options : LeanPrintVerso.TeXBody.Options := {wrapRows := true}) :
    Except String Result := do
  let planned := plan document
  validatePlannedDocument planned
  renderWithTrace planned options

private def variableBinding (name : String) : Binding := {
  id := name, name, type := {tex := "\\mathbb{N}"},
  display := {tex := name ++ " \\in \\mathbb{N}", references := #[name]} }

private def hypothesis : Binding := {
  id := "h", name := "h", kind := .hypothesis,
  type := {tex := "P"}, display := {tex := "h : P", references := #["h"]} }

private def document (body : Logical) : Document := {
  title := "Paragraph fixture"
  blocks := #[.declaration {
    id := "Paragraph.fixture", selectionKey := "paragraph/fixture",
    title := "Paragraph fixture", kind := .theorem, body }] }

private def underUniversal (body : Logical) : Logical :=
  .scope {kind := .universal} #[variableBinding "x"] body

private def checkBoundary (name : String) (body : Logical) : Except String Unit := do
  let result ← checkedRender (document (underUniversal body))
  let statement ← onlyStatement result
  require (statement.paragraph.isNone && statement.continuedParagraph.isNone)
    s!"Paragraph crossed the {name} boundary"
  require (result.asString.contains "\\begin{PrintScope}")
    s!"Expanded {name} scope disappeared"

private def checkBoundaries : Except String Unit := do
  checkBoundary "alternative group" (.group .alternatives "Either" #[
    .formula {tex := "P(x)", references := #["x"]},
    .formula {tex := "Q(x)", references := #["x"]}])
  checkBoundary "scoped condition group" (.group .sequence "" #[
    .formula {tex := "P(x)", references := #["x"]},
    .scope {kind := .universal} #[variableBinding "y"]
      (.formula {tex := "Q(x,y)", references := #["x", "y"]})])
  checkBoundary "nested condition group" (.group .sequence "" #[
    .formula {tex := "P(x)", references := #["x"]},
    .group .sequence "" #[.formula {tex := "Q"}, .formula {tex := "R"}]])
  checkBoundary "three-way equivalence" (.group .equivalence "Equivalent conditions" #[
    .formula {tex := "P"}, .formula {tex := "Q"}, .formula {tex := "R"}])
  checkBoundary "local let" (.letBindings #[{variableBinding "y" with
    value := some {tex := "x", references := #["x"]}}]
    (.formula {tex := "y=x", references := #["x", "y"]}))
  checkBoundary "structured assumption"
    (.assumption {kind := .assumption, label := "If", continuation := "then"}
      #[hypothesis] #[.formula {tex := "P"}] (.formula {tex := "Q(x)", references := #["x"]}))
  -- This legacy scope form is distinct from the structured-premise constructor.
  let assumption := Logical.scope {kind := .assumption} #[hypothesis]
    (.formula {tex := "Q(x)", references := #["x"]})
  checkBoundary "legacy assumption scope" assumption
  let rootAssumption := Logical.scope {kind := .assumption} #[hypothesis]
    (.formula {tex := "Q"})
  let root ← onlyStatement (← checkedRender (document rootAssumption))
  require (root.paragraph.isNone && root.continuedParagraph.isNone)
    "A root assumption scope exposed a sentence fragment"

private def checkAtomicGroups : Except String Unit := do
  for (role, label, connective) in #[(GroupRole.sequence, "The following hold", " and "),
      (.equivalence, "Equivalent conditions", " if and only if ")] do
    let input := document <| .group role label #[.formula {tex := "P"}, .formula {tex := "Q"}]
    let wrapped ← checkedRender input
    let statement ← onlyStatement wrapped
    let candidate ← paragraphCandidate statement
    require (candidate == "\\(P\\)" ++ connective ++ "\\(Q\\)" &&
        statement.continuedParagraph.isSome)
      "Atomic logical group lost its connective, operand order, or continued sentence"
    let plain ← checkedRender input {}
    let disabled ← checkedRender input {wrapRows := true, compactRows := false}
    require ((← onlyStatement plain).paragraph.isNone &&
        (← onlyStatement disabled).paragraph.isNone &&
        plain.trace == wrapped.trace && plain.asString == disabled.asString)
      "Atomic paragraph changed default layout, ignored compactRows, or duplicated the trace"
    require ((wrapped.trace.filter fun event =>
        (event.getObjValAs? String "kind").toOption == some "formula").size == 2)
      "Atomic paragraph did not preserve exactly two mathematical occurrences"
  let scopedInput := document <| .scope {kind := .existential} #[variableBinding "x"]
    (.group .sequence "" #[.formula {tex := "P(x)", references := #["x"]},
      .formula {tex := "Q(x)", references := #["x"]}])
  let candidate ← paragraphCandidate (← onlyStatement (← checkedRender scopedInput))
  require (candidate.contains "\\PrintLogicLabel{such that} \\(P(x)\\) and \\(Q(x)\\)" &&
      !candidate.contains "\\PrintLogicLabel{such that}:")
    "Existential atomic conjunction acquired a list colon or lost its binding"
  let custom := document <| .group .equivalence "A custom heading"
    #[.formula {tex := "P"}, .formula {tex := "Q"}]
  let customResult ← checkedRender custom
  require ((← onlyStatement customResult).paragraph.isNone &&
      customResult.asString.contains "A custom heading")
    "Atomic paragraph silently discarded an authored group heading"
  let customConditions := document <| .group .sequence "Both"
    #[.formula {tex := "P"}, .formula {tex := "Q"}]
  let customConditionResult ← checkedRender customConditions
  require ((← onlyStatement customConditionResult).paragraph.isNone &&
      customConditionResult.asString.contains "Both")
    "Atomic conjunction silently discarded an authored group heading"
  let tall := "\\begin{pmatrix}a&b\\\\c&d\\\\e&f\\end{pmatrix}=A"
  let tallResult ← checkedRender <| document <| .group .sequence ""
    #[.formula {tex := tall}, .formula {tex := "Q"}]
  let tallStatement ← onlyStatement tallResult
  let .command "PrintWrapped" _ tallArgs ← paragraph tallStatement
    | throw "Atomic paragraph bypassed native height measurement"
  require (tallArgs[2]!.asString == tallStatement.block.asString &&
      tallStatement.block.asString.contains "\\begin{PrintConditions}")
    "Tall conjunction lost its complete list fallback"

private def checkTallFallback : Except String Unit := do
  let tall := "\\begin{pmatrix}a&b\\\\c&d\\\\e&f\\end{pmatrix}=A"
  let result ← checkedRender (document (underUniversal (.formula {tex := tall})))
  let statement ← onlyStatement result
  let .command "PrintWrapped" _ args ← paragraph statement
    | throw "Paragraph bypassed native height measurement"
  require (args.size == 3 && args[0]!.asString.contains tall &&
      args[1]!.asString.contains "\\unhbox\\PrintInlineBox" &&
      args[2]!.asString == statement.block.asString)
    "Tall paragraph lost its complete expanded statement fallback"
  require (defaultStyle.contains
    "\\newcommand{\\PrintWrapped}[3]{\\sbox{\\PrintInlineBox}{#1}%\n  \\ifdim\\dimexpr\\ht\\PrintInlineBox+\\dp\\PrintInlineBox\\relax<2\\baselineskip #2\\else #3\\fi}")
    "Wrapping no longer retains the measured height guard"

namespace CompiledParagraphFixture

-- The elaborated value supplies all three quantifiers to the expression bridge.
-- Its theorem-shaped envelope models an open proposition embedded by a proof
-- host; it does not claim this arbitrary inequality has been proved.
def chain : Prop := ∀ n : Nat, ∃ m : Nat, ∀ k : Nat, k + n ≤ k + m
def conjunction : Prop := ∀ n : Nat, n = n ∧ n + 1 = n + 1
def equivalence : Prop := ∀ n m : Nat, n = m ↔ m = n

private def compiledProposition (name : Name) (key : String) : TermElabM Document := do
  let some value := (← getConstInfo name).value?
    | throwError "Missing elaborated proposition fixture"
  let expression ← ((LeanPrint.expression value).run
    {familySubscripts := false, allowShadowing := false}).run' {}
  let expression := expression.setObjVal! "logical" (LeanPrint.Document.logicalTree expression)
  let envelope := Json.mkObj [
    ("name", toJson key), ("title", toJson "Compiled proposition"),
    ("kind", toJson "definition"), ("section", toJson ""), ("doc", toJson ""),
    ("leanType", toJson ""), ("hasSorry", toJson false), ("newPage", toJson false),
    ("htmlMacros", Json.mkObj []), ("hasNotation", toJson false), ("type", expression),
    ("definition", Json.mkObj [
      ("parameters", toJson (#[] : Array Json)), ("lhs", expression),
      ("body", expression), ("isProp", toJson true)])]
  let empty ← LeanPrint.prettySelectedDocument "" #[]
  let bridged ← ofExcept <| LeanPrint.Bridge.Legacy.document
    (empty.setObjVal! "declarations" (toJson #[envelope]))
  let #[.declaration decoded] := bridged.blocks
    | throwError "Expression bridge did not return one logical record"
  let native := {decoded with
    kind := DeclarationKind.theorem,
    definition := none, signature := none}
  return {bridged with blocks := #[.declaration native]}

set_option LeanPrint.compact true in
run_elab do
  let input ← compiledProposition ``chain "paragraph/compiled-chain"
  let wrapped ← ofExcept <| checkedRender input
  let statement ← ofExcept <| onlyStatement wrapped
  let para ← ofExcept <| paragraph statement
  let some continued := statement.continuedParagraph
    | throwError "Missing continued paragraph"
  -- Inspect only the native candidate: the fallback intentionally repeats its
  -- physical alternatives but must never duplicate semantic trace events.
  let .command "PrintWrapped" _ args := para
    | throwError "Full chain did not retain the native paragraph measurement"
  let .command "PrintWrapped" _ continuedArgs := continued
    | throwError "Continued chain did not retain native paragraph measurement"
  let candidate := args[0]!.asString
  let continuedCandidate := continuedArgs[0]!.asString
  unless candidate.startsWith "\\PrintLogicLabel{For every}" &&
      candidate.contains "\\PrintLogicLabel{there exists}" &&
      candidate.contains "\\PrintLogicLabel{for every}" &&
      !candidate.contains "\\PrintLogicLabel{There exists}" &&
      !candidate.contains "\\PrintLogicRow" &&
      !candidate.contains "\\begin{PrintScope}" &&
      continuedCandidate.startsWith "\\PrintLogicLabel{for every}" do
    throwError "Linear quantifier chain was split, reordered, or capitalized mid-sentence:\n{candidate}\ncontinued:\n{continuedCandidate}"
  let planned ← ofExcept <| LeanPrint.Compiler.compileDocument input
  let #[declaration] := planned.planned.blocks.flatMap PlannedBlock.declarations
    | throwError "Compiled paragraph fixture acquired extra declarations"
  unless statement.occurrenceKey == declaration.occurrenceKey do
    throwError "Statement fragment lost its native occurrence identity"
  let plain ← ofExcept <| checkedRender input {}
  let explicitPlain ← ofExcept <| checkedRender input {wrapRows := false}
  let plainStatement ← ofExcept <| onlyStatement plain
  unless plain.asString == explicitPlain.asString && plain.trace == wrapped.trace &&
      plainStatement.paragraph.isNone &&
      plain.asString.contains "\\PrintMeasured" &&
      plain.asString.contains "\\begin{PrintScope}" &&
      !plain.asString.contains "\\PrintWrapped" do
    throwError "Paragraph mode changed default block rendering or mathematical trace"
  let paths := wrapped.trace.filterMap fun event =>
    (event.getObjValAs? String "path").toOption
  unless paths.toList.eraseDups.length == paths.size do
    throwError "Paragraph alternatives traversed a native occurrence more than once"
  let scopes := wrapped.trace.filter fun event =>
    (event.getObjValAs? String "kind").toOption == some "scope"
  let formulas := wrapped.trace.filter fun event =>
    (event.getObjValAs? String "kind").toOption == some "formula"
  unless scopes.size == 3 && formulas.size == 4 do
    throwError "Expected exactly three binder formulas and one terminal formula"
  let binderIds := scopes.flatMap fun event =>
    ((event.getObjValAs? (Array String) "binderIds").toOption).getD #[]
  unless binderIds.size == 3 && binderIds.toList.eraseDups.length == 3 do
    throwError "Quantified bindings were duplicated or omitted"

set_option LeanPrint.compact true in
run_elab do
  for (name, connective) in #[(``conjunction, " and "), (``equivalence, " if and only if ")] do
    let input ← compiledProposition name ("paragraph/" ++ name.toString)
    let wrapped ← ofExcept <| checkedRender input
    let candidate ← ofExcept <| paragraphCandidate (← ofExcept <| onlyStatement wrapped)
    unless candidate.contains connective && candidate.startsWith "\\PrintLogicLabel{For every}" &&
        !candidate.contains "\\item" do
      throwError "Compiled logical group did not expose its full quantified paragraph: {candidate}"
    let plain ← ofExcept <| checkedRender input {}
    unless plain.trace == wrapped.trace do
      throwError "Compiled atomic group changed its native formula trace"

end CompiledParagraphFixture

run_elab do
  ofExcept checkBoundaries
  ofExcept checkAtomicGroups
  ofExcept checkTallFallback

def main : IO Unit :=
  IO.println "Native paragraph fragments: compiled chains and atomic groups, scope boundaries, occurrence trace, default layout and tall fallback passed"
