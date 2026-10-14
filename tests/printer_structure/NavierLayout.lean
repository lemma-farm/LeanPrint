import AnalysisDefsTargets.NavierStokes

open Lean Meta Elab Command LeanTeX

/-- Exercise constructor, let, and additive-numerator layout on the actual
source definition, preserving its expression and printer registrations. -/
elab "#navier_constructor" : command => do
  let printed ← liftTermElabM do
    let info ← getConstInfoDefn ``NavierStokes.PaperOuterAppendix.fromFields
    lambdaTelescope info.value fun _ body =>
      withOptions (·.setBool `LeanTeX.navigation true) <| runLatexPP body
  let tex := printed.render.1.plain
  for needle in ["\\left\\langle \\begin{aligned}", "\\text{let }", "\\text{in }", "\\frac{\\begin{aligned}", "\\\\&{}-"] do
    unless (tex.splitOn needle).length > 1 do
      throwError "Missing constructor layout boundary {needle}: {tex}"
  liftIO <| IO.FS.writeFile "output/acceptance/navier-constructor-layout.tex" tex

#navier_constructor

elab "#navier_definition " declaration:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  let printed ← liftTermElabM do
    let info ← getConstInfoDefn name
    lambdaTelescope info.value fun _ body => runLatexPP body
  liftIO <| IO.FS.writeFile ("output/acceptance/" ++ name.toString.replace "." "-" ++ "-layout.tex") printed.render.1.plain

elab "#navier_statement " declaration:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  let printed ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescope info.type fun _ body => runLatexPP body
  liftIO <| IO.FS.writeFile ("output/acceptance/" ++ name.toString.replace "." "-" ++ "-layout.tex") printed.render.1.plain

#navier_definition NavierStokes.FiniteCorrection.curl
#navier_statement NavierStokes.PaperReference.reference_bounds
