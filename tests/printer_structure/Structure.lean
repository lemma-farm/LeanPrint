import LeanTeX.Builtins

open Lean Lean.Meta Lean.Elab.Command LeanTeX

private def owners : Tex → Array SemanticReference
  | .text _ | .fallback .. => #[]
  | .append a b => owners a ++ owners b
  | .reference target body => #[target] ++ owners body

private def require (condition : Bool) (message : String) : MetaM Unit :=
  unless condition do throwError message

-- Distinct constants may intentionally have identical mathematical typography.
def firstX : Nat := 1
def secondX : Nat := 2
latex_pp_const_rule firstX := pure (LatexData.atomString "x")
latex_pp_const_rule secondX := pure (LatexData.atomString "x")

run_elab do
  withOptions (·.setBool `LeanTeX.navigation true) do
    let first ← runLatexPP (mkConst ``firstX)
    let second ← runLatexPP (mkConst ``secondX)
    require (first.latex.1 == "x" && second.latex.1 == "x") "constant spelling changed"
    require ((owners first.render.1).any (·.identity == .constant ``firstX)) "first constant identity lost"
    require ((owners second.render.1).any (·.identity == .constant ``secondX)) "second constant identity lost"
    withLocalDeclD `x (mkConst ``Nat) fun outer =>
      withLocalDeclD `x (mkConst ``Nat) fun inner => do
        let printer : LatexPrinterM LatexData := do
          let a ← latexPP outer
          let b ← latexPP inner
          let c ← latexPP outer
          pure (LatexData.atomText tex!"{a}+{b}+{c}")
        let rendered ← (printer.run {}).run' {}
        let refs := owners rendered.render.1
        require (rendered.latex.1 == "x+x+x") "local spelling changed"
        require (refs.size == 3) "ownership count differs"
        require (refs[0]!.identity == .local outer.fvarId!) "outer binder identity lost"
        require (refs[1]!.identity == .local inner.fvarId!) "shadowed binder identity lost"
        require (refs[2]!.identity == .local outer.fvarId!) "repeated binder identity lost"
        require (refs[0]!.occurrence != refs[2]!.occurrence) "repeated occurrences conflated"
        let compound := (LatexData.frac rendered first).sup second
        require ((owners compound.render.1).size == 5) "fraction/script composition erased owners"
        require (!(compound.latex.1.splitOn "htmlData").length > 1) "identity leaked into TeX"

def lateExpression : LatexPrinter := fun _ => pure (LatexData.atomString "late")
def lateApplication : LatexAppPrinter := fun _ _ _ => pure (LatexData.atomString "late-app")
def earlyApplication : LatexAppPrinter := fun _ _ _ => pure (LatexData.atomString "early-app")

run_elab do
  let key := `const.firstX
  latexPPAppAttribute.ext.add {
    key, declName := ``earlyApplication, isBuiltin := false, value := earlyApplication
  } .global
  let snapshot := capturePrinterSnapshot (← getEnv)
  latexPPAttribute.ext.add {
    key, declName := ``lateExpression, isBuiltin := false, value := lateExpression
  } .global
  latexPPAppAttribute.ext.add {
    key, declName := ``lateApplication, isBuiltin := false, value := lateApplication
  } .global
  require ((← runLatexPP (mkConst ``firstX)).latex.1 == "late") "late expression rule not active"
  let lateApp ← ((latexPPAppFor key (mkConst ``firstX) #[] #[]).run {}).run' {}
  require (lateApp.latex.1 == "late-app") "late application rule not active"
  let restored ← restorePrinterSnapshot (← getEnv) snapshot
  withEnv restored do
    require ((← runLatexPP (mkConst ``firstX)).latex.1 == "x") "later rule leaked into captured expression dispatch"
    let earlyApp ← ((latexPPAppFor key (mkConst ``firstX) #[] #[]).run {}).run' {}
    require (earlyApp.latex.1 == "early-app") "later rule leaked into captured application dispatch"
    let again := capturePrinterSnapshot (← getEnv)
    for entry in snapshot.expressions do
      require ((again.expressions.filter (·.key == entry.key)).map (·.declName) ==
        (snapshot.expressions.filter (·.key == entry.key)).map (·.declName)) "expression dispatch order changed"

run_elab do
  let env := latexPPAttribute.ext.modifyState (← getEnv) fun state =>
    { state with erased := state.erased.insert ``lateExpression }
  let frozen := capturePrinterSnapshot env
  require (!frozen.expressions.any (·.declName == ``lateExpression)) "erased rule captured as active"
  let restored ← restorePrinterSnapshot (← getEnv) frozen
  withEnv restored do
    require ((← runLatexPP (mkConst ``firstX)).latex.1 == "x") "erased rule resurrected"

-- Generated-source provenance and safe typography do not depend on the legacy option.
run_elab do
  withOptions (·.setBool `LeanTeX.leanFallback false) do
    let data ← ((defaultLatexPP (mkConst ``firstX)).run {}).run' {}
    require data.isFallback "default printer lacks fallback evidence"
    require (data.render.1.fallbackSources == #["firstX"]) "generated Lean source missing"
    require (data.latex.1 == "\\LeanCode{firstX}") "fallback is not safe generated-source typography"
    let composed := LatexData.frac (LatexData.atomString "1") data
    require composed.isFallback "composition erased fallback evidence"

-- Name component boundaries and constructor tags are part of the identity.
#guard referenceId (.str .anonymous "a.b") != referenceId (.str (.str .anonymous "a") "b")
#guard referenceId (.str .anonymous "12") != referenceId (.num .anonymous 12)
#guard referenceId (.str .anonymous "") != referenceId .anonymous
#guard (referenceId (.str (.num .anonymous 12) "α_β")).toList.all
  (fun c => c.isDigit || c == '_')

#guard escapeLeanText "α_\\{}$%#&^~" ==
  "\\char945{}\\_\\textbackslash{}\\{\\}\\$\\%\\#\\&\\textasciicircum{}\\textasciitilde{}"
