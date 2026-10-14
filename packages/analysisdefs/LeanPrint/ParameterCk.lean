import AnalysisDefs.Analysis.ParameterCk
import LeanPrint.AnalysisRelations
import LeanPrint.BasicStructures
import LeanPrint.Export

/-! Maximum-component C^k sizes in one distinguished real parameter.
The derivative-value set includes zero even for empty families or domains.
Derivatives remain multilinear maps taken within the specified parameter set;
the displayed norms are their actual operator norms. The real conditional
supremum and its boundedness hypotheses are unchanged. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

/-- A component-first family sometimes comes from the literal reindexing
`fun i X η => f X η i`. Only this exact permutation may display as `f`. -/
private def parameterFamilyDisplay (family : Expr) : Expr := Id.run do
  let .lam _ _ (.lam _ _ (.lam _ _ body _) _) _ := family.consumeMData | return family
  let args := body.getAppArgs
  if args.size < 3 then return family
  let tail := args.extract (args.size - 3) args.size
  if tail != #[.bvar 1, .bvar 0, .bvar 2] then return family
  let original := mkAppN body.getAppFn (args.extract 0 (args.size - 3))
  if original.hasLooseBVars then return family
  return original

/-- Open genuine local variables before printing the comprehension. This avoids
capturing ambient names in a family, a domain, or the differentiability order. -/
private def parameterValues (whole index k S J family : Expr) : LatexPrinterM LatexData := do
  let iname ← getUnusedName `i whole
  withLocalDeclD iname index fun i => do
    let xname ← getUnusedName `X whole
    withLocalDeclD xname (mkConst ``Real) fun X => do
      let nname ← getUnusedName `n whole
      withLocalDeclD nname (mkConst ``Nat) fun n => do
        let ename ← getUnusedName `η whole
        withLocalDeclD ename (mkConst ``Real) fun η => do
          let component := (mkAppN family #[i, X]).headBeta
          let derivative ← mkAppM ``iteratedFDerivWithin #[mkConst ``Real, n, component, J, η]
          let size ← mkAppM ``norm #[derivative]
          let bounds : Array Tex := #[
            (← textOf i) ++ "\\in " ++ (← textOf index),
            (← textOf X) ++ "\\in " ++ (← textOf S),
            (← textOf n) ++ "\\in\\mathbb N,\\;" ++ (← textOf n) ++ "\\le " ++ (← textOf k),
            (← textOf η) ++ "\\in " ++ (← textOf J)]
          let conditions := "\\begin{aligned}[t]&" ++ Tex.intercalate ",\\\\&" bounds ++ "\\end{aligned}"
          return atomTex ("\\{0\\}\\cup" ++ setComprehensionTex (← textOf size) conditions true)


@[latex_pp_app any] def parameterCkApp : LatexAppPrinter := fun f raw _ => do
  let .const name _ := f | failure
  guard ((← lookup name).isNone)
  match name, raw with
  | ``AnalysisDefs.Analysis.parameterJetValues, #[index, k, S, J, family] =>
    parameterValues (mkAppN f raw) index k S J family
  | ``AnalysisDefs.Analysis.parameterCkSize, #[_, k, S, J, family] =>
    return (enclosed "\\lVert " "\\rVert" (← latexPP (parameterFamilyDisplay family))).sub
      (rowTex tex!"C^\{{← textOf k}}_\{\\eta}({← textOf S}\\times {← textOf J}),\\max")
  | _, _ => failure

end MathPresentation
