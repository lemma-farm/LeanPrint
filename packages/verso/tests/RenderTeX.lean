import LeanPrintVerso.RenderTeX

open Lean LeanPrint.Core LeanPrintVerso.RenderTeX

private def binder : Binding := {
  id := "x", name := "x", type := {tex := "\\mathbb{N}"},
  display := {tex := "x : \\mathbb{N}", references := #["x"]} }

private def fallback : Formula := {
  tex := "\\LeanCode{opaque_rhs}",
  leanFallback := some "∀ α → ℝ x_<&>$ NavierStokes.GlobalSlowProfiles.radiusSquared" }

private def hypothesis : Binding := {
  id := "h", name := "h", type := {tex := "P"},
  display := {tex := "h : P"}, kind := .hypothesis }

private def literalText := "exact source ∀ α → ℝ x_<&>$"

private def sample : PlannedDocument := plan {
  title := "TeX sample"
  blocks := #[
    .section "one" "First" 1 #[
      .declaration {
        id := "Sample.statement", title := "A statement", kind := .theorem,
        body := .scope {kind := .universal} #[binder]
          (.group .sequence "Both" #[
            .formula {tex := "x = x", references := #["x"]},
            .formula {tex := "x + 1 > x", references := #["x"]}]) },
      .declaration {
        id := "Sample.definition", title := "A definition", kind := .definition,
        body := .formula fallback,
        definition := some {lhs := {tex := "f(x)"}, body := .formula fallback} },
      .declaration {
        id := "Sample.assumption", title := "An implication", kind := .theorem,
        doc := "Comment ∀ α → ℝ x_<&>$",
        body := .assumption {kind := .assumption, continuation := "Therefore"}
          #[hypothesis] #[.formula {tex := "P"}] (.formula {tex := "Q"}) }],
    .paragraph "Literal x_<&>$ remains prose.",
    .paragraph "Code `x_<&>$` remains code.",
    .paragraph "Unicode prose: ∀ α → ℝ.",
    .paragraph "Cost $5; incomplete $$x. Literal \\$7.",
    .literal {file := "Sample.lean", startByte := 0, endByte := literalText.utf8ByteSize, text := literalText}] }

private def output := renderWithTrace sample

private def nestedCode :=
  "NavierStokes.SlowExpansionResidual.previous (fun j => NavierStokes.SlowExpansionResidual.omegaCoefficient h f j w) n"

private def mixedMath : Formula := {
  tex := "\\frac{\\LeanCode{" ++ nestedCode ++ "}}{2} + α",
  fragments := #[.text "\\frac{", .reference {id := "17"}
    #[.group #[.fallback ("\\LeanCode{" ++ nestedCode ++ "}") nestedCode]],
    .text "}{2} + α"] }

private def mixedMathDocument : PlannedDocument := plan {
  title := "Mixed mathematical fallback"
  assets := {glyphs := Json.mkObj [("α", toJson "\\alpha")]}
  blocks := #[.formula mixedMath,
    .declaration {
      id := "Sample.mixed", title := "Mixed equation", kind := .definition,
      body := .formula mixedMath,
      definition := some {lhs := {tex := "f(x)"}, body := .formula mixedMath}},
    .declaration {
      id := "Sample.mixedConditions", title := "Mixed condition", kind := .theorem,
      body := .group .sequence "Conditions" #[.formula mixedMath, .formula {tex := "x=x"}]}] }

#guard match renderWithTrace mixedMathDocument with
  | .ok result =>
    let tex := result.asString
    let withoutBreaks := tex.replace "\\allowbreak{}" ""
    tex.contains "\\frac{\\PrintMathCode{N\\allowbreak{}a" &&
    withoutBreaks.contains (nestedCode ++ "}}{2} + \\alpha") &&
    tex.contains "f(x) := \\frac{\\PrintMathCode{" &&
    tex.contains "\\(\\displaystyle \\frac{\\PrintMathCode{" &&
    !tex.contains "\\LeanCode{" &&
    result.trace.any (fun event =>
      (event.getObjValAs? String "tex").toOption == some mixedMath.tex)
  | .error _ => false

private def escapedSource := "∀ α → ℝ x_<&>$\\{}^~#\n\t"

private def escapedCode := "\\LeanCode{" ++ LeanTeX.escapeLeanText escapedSource ++ "}"

private def customFragmentMath : Formula := {
  tex := "\\frac{x}{2}+\\alpha+\\LeanCode{visible}",
  fragments := #[.text "\\frac{", .reference {id := "18"} #[.fallback "x" "y"],
    .text "}{2}+", .group #[.fallback "\\alpha" "DO_NOT_RENDER_UNRELATED"], .text "+",
    .fallback "\\LeanCode{visible}" "DO_NOT_RENDER_HIDDEN"] }

private def sourceEncodingDocument : PlannedDocument := plan {
  title := "Fallback source encoding"
  blocks := #[
    .formula {tex := escapedCode, leanFallback := some escapedSource},
    .formula {
      tex := "\\frac{" ++ escapedCode ++ "}{2}",
      fragments := #[.text "\\frac{", .fallback escapedCode escapedSource, .text "}{2}"]},
    .formula customFragmentMath] }

#guard match renderWithTrace sourceEncodingDocument with
  | .ok result =>
    let tex := result.asString.replace "\\allowbreak{}" ""
    let escaped := "\\char8704{} \\char945{} \\char8594{} \\char8477{} x\\_<\\&>\\$\\textbackslash{}\\{\\}\\textasciicircum{}\\textasciitilde{}\\#  "
    tex.contains ("\\texttt{" ++ escaped ++ "}") &&
    tex.contains ("\\frac{\\PrintMathCode{" ++ escaped ++ "}}{2}") &&
    tex.contains ("\\PrintDisplay{" ++ customFragmentMath.tex ++ "}") &&
    !tex.contains "DO_NOT_RENDER" &&
    result.trace.any (fun event =>
      (event.getObjValAs? String "tex").toOption == some customFragmentMath.tex)
  | .error _ => false

private def multiAssumption : PlannedDocument := plan {
  title := "A multi-premise assumption"
  blocks := #[.declaration {
    id := "Sample.multiAssumption", title := "Assumptions", kind := .theorem,
    body := .assumption {kind := .assumption, label := "If", continuation := "then"}
      #[hypothesis, {hypothesis with
        id := "h2", name := "h2", type := {tex := "R"},
        display := {tex := "h2 : R"}}]
      #[.formula {tex := "P"}, .formula {tex := "R"}] (.formula {tex := "Q"})}] }

#guard match renderWithTrace multiAssumption with
  | .ok result =>
    result.asString.contains "\\PrintScopeNeedspace{\\PrintLogicRow{If}{}\n\\begin{PrintConditions}" &&
    (result.trace.filter fun event =>
      (event.getObjValAs? String "kind").toOption == some "formula" &&
      [some "P", some "R"].contains ((event.getObjValAs? String "tex").toOption)).size == 2
  | .error _ => false

private def compactScope (continuation : String) : PlannedDocument := plan {
  title := "Quantified sentence", blocks := #[.declaration {
    id := "Sample.compact", title := "Compact", kind := .theorem,
    body := .scope {kind := .universal, continuation, inferContinuation := false}
      #[binder] (.formula {tex := "P(x)", references := #["x"]}) }] }

#guard match render (compactScope "") with
  | .ok tex => tex.contains "\\PrintLogicLabel{For every}\\enspace \\(x : \\mathbb{N}\\),\\quad \\(P(x)\\)" &&
    !tex.contains "\\(x : \\mathbb{N}\\):\\quad"
  | .error _ => false

#guard match render (compactScope "such that") with
  | .ok tex => tex.contains "\\(x : \\mathbb{N}\\)\\enspace \\PrintLogicLabel{such that}\\quad \\(P(x)\\)" &&
    !tex.contains "\\PrintLogicLabel{such that},"
  | .error _ => false

private def conditionScope (kind : ScopeKind) (continuation heading : String) : PlannedDocument := plan {
  title := "Condition introduction", blocks := #[.declaration {
    id := "Sample.conditions", title := "Conditions", kind := .theorem,
    body := .scope {kind, continuation, inferContinuation := false} #[binder]
      (.group .sequence heading #[.formula {tex := "P(x)"}, .formula {tex := "Q(x)"}]) }] }

#guard match render (conditionScope .universal "the following hold" "") with
  | .ok tex => tex.contains "\\PrintLogicLabel{the following hold}:" &&
    !tex.contains "\\PrintLogicLabel{the following hold}::"
  | .error _ => false

#guard match render (conditionScope .comprehension "such that the following hold" "") with
  | .ok tex => tex.contains "\\PrintLogicRow{Consists of}" &&
    tex.contains "\\PrintLogicLabel{such that the following hold}:" &&
    !tex.contains ",\\enspace \\PrintLogicLabel{such that the following hold}"
  | .error _ => false

#guard match render (conditionScope .universal "" "Both separately") with
  | .ok tex => tex.contains "\\PrintLogicRow{For every}{\\(x : \\mathbb{N}\\)}" &&
    tex.contains "\\PrintLogicRow{Both separately}{}" &&
    !tex.contains "\\(x : \\mathbb{N}\\):"
  | .error _ => false

private def momentsScope (childLabel : String) : PlannedDocument := plan {
  title := "Moment bounds", blocks := #[.declaration {
    id := "Sample.moments", title := "Moments", kind := .theorem,
    body := .scope {kind := .existential} #[{
        id := "C", name := "C", type := {tex := "\\mathbb R"},
        display := {tex := "C \\geq 1", references := #["C"]} }]
      (.scope {kind := .universal, label := childLabel} #[{
          id := "epsilon", name := "epsilon", type := {tex := "\\mathbb R"},
          display := {tex := "\\varepsilon \\in \\mathbb R", references := #["epsilon"]} }]
        (.group .sequence "The following hold" #[
          .formula {tex := "a(\\varepsilon) \\leq C", references := #["epsilon", "C"]},
          .formula {tex := "b(\\varepsilon) \\leq C", references := #["epsilon", "C"]}])) }] }

#guard match renderWithTrace (momentsScope "") with
  | .ok result => result.asString.contains
      "\\PrintLogicLabel{such that}\\enspace \\PrintLogicLabel{for every}\\enspace \\(\\varepsilon \\in \\mathbb R\\),\\enspace \\PrintLogicLabel{the following hold}:" &&
    !result.asString.contains "\\PrintLogicLabel{such that};" &&
    result.trace.any (fun event => (event.getObjValAs? String "label").toOption == some "For every") &&
    (result.trace.filter fun event => (event.getObjValAs? String "kind").toOption == some "formula").size == 4
  | .error _ => false

#guard match render (momentsScope "NASA convention") with
  | .ok tex => tex.contains "\\PrintLogicLabel{such that}\\enspace \\PrintLogicLabel{NASA convention}" &&
    !tex.contains "nASA convention"
  | .error _ => false

#guard output.isOk
#guard match output with
  | .ok result =>
    let tex := result.asString
    let withoutBreaks := tex.replace "\\allowbreak{}" ""
    (tex.splitOn "\\begin{PrintConditions}").length > 1 &&
    (tex.splitOn "x = x").length > 1 &&
    (result.trace.filter fun event =>
      (event.getObjValAs? String "kind").toOption == some "formula" &&
      (event.getObjValAs? String "tex").toOption == some "x = x").size == 1 &&
    (withoutBreaks.splitOn "\\char8704{} \\char945{} \\char8594{} \\char8477{} x\\_<\\&>\\$ NavierStokes.GlobalSlowProfiles.radiusSquared").length > 1 &&
    (tex.splitOn "\\allowbreak{}").length > 20 &&
    (tex.splitOn "\\-").length == 1 &&
    (tex.splitOn "x\\_\\textless{}\\&\\textgreater{}\\$").length > 1 &&
    (tex.splitOn "Cost \\$5; incomplete \\$\\$x").length > 1 &&
    (tex.splitOn "\\PrintIdentity{Lean}{\\textcolor{leanname}{\\textsf{statement}}}").length > 1 &&
    (tex.splitOn "\\mdseries\\sffamily #1").length > 1 &&
    !(tex.splitOn "\\LeanCode").length > 1 &&
    (tex.splitOn "\\label{decl:").length == 4
  | .error _ => false

#guard match output with
  | .ok result =>
    let events := result.trace
    events.any (fun event => (event.getObjValAs? String "kind").toOption == some "scope") &&
    events.any (fun event => (event.getObjValAs? String "kind").toOption == some "group") &&
    events.any (fun event => (event.getObjValAs? String "kind").toOption == some "assumption") &&
    (events.filter fun event =>
      (event.getObjValAs? String "kind").toOption == some "formula" &&
      (event.getObjValAs? String "tex").toOption == some "P").size == 1 &&
    (events.filter fun event => (event.getObjValAs? String "kind").toOption == some "declaration").size == 3
  | .error _ => false

private def registeredMacro : PlannedDocument := plan {
  title := "Macro", blocks := #[.formula {tex := "\\PrintUnsupported{P}"}] }
#guard match render registeredMacro with
  | .ok tex => (tex.splitOn "\\PrintDisplay{\\PrintUnsupported{P}}").length > 1
  | .error _ => false

private def repeated : PlannedDocument := plan {
  title := "Repeated", blocks := #[
    .declaration {id := "Same", title := "First", kind := .theorem, body := .formula {tex := "P"}},
    .inclusion "again" #[.declaration {
      id := "Same", title := "Second", kind := .theorem, body := .formula {tex := "Q"}}]] }
#guard match render repeated with
  | .ok tex => (tex.splitOn "\\label{decl:").length == 3
  | .error _ => false

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match render sample with
    | .ok tex => IO.FS.writeFile path tex; return 0
    | .error error => IO.eprintln error; return 1
  | _ => IO.eprintln "usage: lean --run RenderTeX.lean OUTPUT.tex"; return 2
