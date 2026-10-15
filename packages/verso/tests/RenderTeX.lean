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
    (withoutBreaks.splitOn "∀ α → ℝ x\\_\\textless{}\\&\\textgreater{}\\$ NavierStokes.GlobalSlowProfiles.radiusSquared").length > 1 &&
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
