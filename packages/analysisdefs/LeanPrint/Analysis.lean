import AnalysisDefs.Analysis.Differential
import AnalysisDefs.Analysis.Holder
import AnalysisDefs.Analysis.Local
import AnalysisDefs.Analysis.SpaceTime
import AnalysisDefs.Analysis.Sobolev
import AnalysisDefs.Analysis.SchwartzFunctions
import AnalysisDefs.Geometry.Domain
import AnalysisDefs.Geometry.Parabolic
import LeanPrint.Mathematics

open Lean Meta LeanTeX LeanPrint
namespace MathPresentation

latex_pp_const_rule AnalysisDefs.Analysis.spatialDerivative := pure <| atom "D_x"
latex_pp_const_rule AnalysisDefs.Analysis.spatialLaplacian := pure <| atom "\\Delta_x"
latex_pp_const_rule AnalysisDefs.Analysis.timeDerivative := pure <| atom "\\partial_t"

def oneDimensionalSpatialField (g : Expr) : MetaM Bool := do
  let .forallE _ domain _ _ ← whnf (← inferType g) | return false
  isDefEq domain (← mkAppM ``AnalysisDefs.SpaceTime #[mkNatLit 1])

/-- Count consecutive occurrences of the same coordinate operator, without
commuting mixed derivatives. The one-dimensional spatial Laplacian contributes
two x derivatives; in higher or unknown dimensions it remains a Laplacian. -/
partial def coordinateDerivativeOrder (operator : Name) (i g : Expr) (order : Nat) :
    LatexPrinterM (Nat × Expr) := do
  let args ← explicitArgs g.getAppArgs (← getParamKinds g)
  if g.getAppFn.isConstOf operator then
    if let #[j, h] := args then
      if ← isDefEq i j then return ← coordinateDerivativeOrder operator i h (order + 1)
  if operator == ``AnalysisDefs.Analysis.spatialCoordinateDerivative &&
      g.getAppFn.isConstOf ``AnalysisDefs.Analysis.spatialLaplacian then
    if let #[h] := args then
      if ← oneDimensionalSpatialField h then
        return ← coordinateDerivativeOrder operator i h (order + 2)
  if g.getAppFn.isConstOf ``Nat.iterate then
    if let #[op, count, h] := args then
      if op.getAppFn.isConstOf operator then
        let indices ← explicitArgs op.getAppArgs (← getParamKinds op)
        if let #[j] := indices then
          if ← isDefEq i j then
            if let some k := (← whnf count).rawNatLit? then
              return ← coordinateDerivativeOrder operator i h (order + k)
  return (order, g)

def coordinateFunction (operator : Name) (i g : Expr) (order := 1) : LatexPrinterM LatexData := do
  let (order, base) ← coordinateDerivativeOrder operator i g order
  partialDerivativeFunction (← cartesianCoordinateLabel i) order base

def spatialLaplacianFunction (g : Expr) : LatexPrinterM LatexData := do
  if ← oneDimensionalSpatialField g then
    let i ← mkNumeral (mkApp (mkConst ``Fin) (mkNatLit 1)) 0
    return ← coordinateFunction ``AnalysisDefs.Analysis.spatialCoordinateDerivative i g 2
  return atom "\\Delta_x " ++ (← latexPP g).protectLeft funAppBP

@[latex_pp_app any] def spatialCoordinateApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``AnalysisDefs.Analysis.coordinateDerivative, #[i, g]
  | ``AnalysisDefs.Analysis.spatialCoordinateDerivative, #[i, g] => coordinateFunction n i g
  | ``AnalysisDefs.Analysis.coordinateDerivative, #[i, g, x]
  | ``AnalysisDefs.Analysis.spatialCoordinateDerivative, #[i, g, x] =>
    return applied (← coordinateFunction n i g) (← latexPP x)
  | ``Nat.iterate, #[op, count, g] | ``Nat.iterate, #[op, count, g, _] =>
    let .const operator _ := op.getAppFn | failure
    guard (operator == ``AnalysisDefs.Analysis.coordinateDerivative ||
      operator == ``AnalysisDefs.Analysis.spatialCoordinateDerivative)
    let #[i] ← explicitArgs op.getAppArgs (← getParamKinds op) | failure
    let some order := (← whnf count).rawNatLit? | failure
    let value ← coordinateFunction operator i g order
    if a.size == 4 then return applied value (← latexPP a[3]!) else return value
  | ``DFunLike.coe, #[g, x] =>
    let some i ← unitCoordinate? x | failure
    let some ds := cargs? g ``AnalysisDefs.Analysis.spatialDerivative | failure
    return applied (← coordinateFunction ``AnalysisDefs.Analysis.spatialCoordinateDerivative
      i ds[ds.size - 2]!) (← latexPP ds.back!)
  | _, _ => failure

/-- Shared mathematical vocabulary is presented here, independently of any paper.
Definitions that merely package geometry/localization are unfolded through Lean,
so the renderer does not maintain a second handwritten mathematical definition. -/
@[latex_pp_app any] def analysisApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``AnalysisDefs.Space, #[d] => return atomTex tex!"\\mathbb R^\{{← textOf d}}"
  | ``AnalysisDefs.SpaceTime, #[d] => return rowTex tex!"\\mathbb R^\{{← textOf d}}\\times\\mathbb R"
  | ``AnalysisDefs.SpaceTime.origin, #[_] => return atom "0"
  | ``AnalysisDefs.SpaceTime.cylinder, #[u, i] =>
    return (← latexPP u).protectRight 60 ++ LatexData.nonAssocOp "\\times " 60 ++ (← latexPP i).protectLeft 60
  | ``AnalysisDefs.SpaceTime.x, #[z] => return atomTex tex!"x_\{{← textOf z}}"
  | ``AnalysisDefs.SpaceTime.t, #[z] => return atomTex tex!"t_\{{← textOf z}}"
  | ``AnalysisDefs.SpaceTime.spaceSlice, _
  | ``AnalysisDefs.SpaceTime.timeSlice, _ =>
    let some unfolded ← unfoldDefinition? (mkAppN f raw) (ignoreTransparency := true) | failure
    latexPP (← Core.betaReduce unfolded)
  | ``AnalysisDefs.Analysis.TestFunctions, #[domain, target] =>
    return applied ((atom "C").sub (atom "c") |>.sup (atom "\\infty"))
      (LatexData.intercalate ";" #[← latexPP domain, ← latexPP target])
  | ``AnalysisDefs.Analysis.SchwartzFunctions, #[domain, target] =>
    return applied (atom "\\mathcal S")
      (LatexData.intercalate ";" #[← latexPP domain, ← latexPP target])
  | ``AnalysisDefs.Analysis.h1Norm, #[g, domain, mu] =>
    let suffix ← if ← isLebesgue mu then pure ("" : Tex) else pure (";" ++ (← textOf mu))
    return atomTex tex!"\\|{← textOf g}\\|_\{H^1({← textOf domain}{suffix})}"
  | ``AnalysisDefs.Analysis.spatialDerivative, #[g] =>
    return atom "D_x " ++ (← latexPP g).protectLeft funAppBP
  | ``AnalysisDefs.Analysis.spatialLaplacian, #[g] =>
    spatialLaplacianFunction g
  | ``AnalysisDefs.Geometry.IsCompactlyContained, #[u, v] =>
    return (← latexPP u).protectRight 50 ++ LatexData.nonAssocOp "\\Subset " 50 ++ (← latexPP v).protectLeft 50
  | ``AnalysisDefs.Analysis.Near, _
  | ``AnalysisDefs.Analysis.LocallyOn, _
  | ``AnalysisDefs.Analysis.OnCompacts, _
  | ``AnalysisDefs.Analysis.HasWeakSpatialDerivativeOn, _
  | ``AnalysisDefs.Parabolic.backwardCylinderIoc, _
  | ``AnalysisDefs.Parabolic.backwardCylinderIoo, _ =>
    let some unfolded ← unfoldDefinition? (mkAppN f raw) (ignoreTransparency := true) | failure
    latexPP (← Core.betaReduce unfolded)
  | ``AnalysisDefs.Analysis.HasWeakDerivativeOn, #[domain, u, du, mu] =>
    let measure ← if ← isLebesgue mu then pure ("" : Tex) else
      pure tex!"\\text\{ with respect to }{← textOf mu}"
    return (rowTex tex!"{← textOf du}\\text\{ is the weak derivative of }{← textOf u}\\text\{ in }{← textOf domain}{measure}")
      |>.resetBP (.NonAssoc 50) (.NonAssoc 50)
  | ``AnalysisDefs.Analysis.aeHolderNormOn, #[u, g, gamma, mu] =>
    let suffix ← if ← isLebesgue mu then pure ("" : Tex) else pure (";" ++ (← textOf mu))
    return atomTex tex!"\\|{← textOf g}\\|_\{C^\{{← textOf gamma}}_\{\\mathrm\{ae}}({← textOf u}{suffix})}"
  | ``AnalysisDefs.Analysis.hilbertSchmidtPairing, #[u, v] =>
    return atomTex tex!"\\langle {← textOf u},{← textOf v}\\rangle_\{\\mathrm\{HS}}"
  | ``AnalysisDefs.Parabolic.hausdorffMeasure, #[d, s] =>
    return atomTex tex!"\\mathcal H^\{{← textOf s}}_\{\\mathrm\{par},\\mathbb R^\{{← textOf d}}\\times\\mathbb R}"
  | ``AnalysisDefs.Analysis.spatialDerivative, #[g, z] =>
    return applied (atom "D_x " ++ (← latexPP g)) (← latexPP z)
  | ``AnalysisDefs.Analysis.spatialGradient, #[g, z] =>
    return applied (atom "\\nabla_x " ++ (← latexPP g)) (← latexPP z)
  | ``AnalysisDefs.Analysis.spatialLaplacian, #[g, z] =>
    return applied (← spatialLaplacianFunction g) (← latexPP z)
  | ``AnalysisDefs.Analysis.timeDerivative, #[g, z] =>
    return applied (atom "\\partial_t " ++ (← latexPP g)) (← latexPP z)
  | ``AnalysisDefs.Analysis.spatialDivergence, #[g, z] =>
    return applied (atom "\\operatorname{div}_x " ++ (← latexPP g)) (← latexPP z)
  | ``AnalysisDefs.RealSpaceTime.timeDerivative, #[g, x, t] =>
    return applied (atom "\\partial_t " ++ (← latexPP g))
      (LatexData.intercalate "," #[← latexPP x, ← latexPP t])
  | ``AnalysisDefs.RealSpaceTime.spatialLaplacian, #[g, x, t] =>
    return applied (← partialDerivativeFunction (atom "x") 2 g)
      (LatexData.intercalate "," #[← latexPP x, ← latexPP t])
  | _, _ => failure

end MathPresentation

-- These declarations may themselves be open in the editor. Name-based metadata
-- avoids importing/redeclaring the module being edited; both clients see it.
run_cmd LeanPrint.addView `AnalysisDefs.Fluids.NavierStokes.Data.Dxu {kind := "symbol", tex := "D_xu"}
run_cmd LeanPrint.addView `AnalysisDefs.Fluids.NavierStokes.NSEData.Dxu {kind := "symbol", tex := "D_xu"}

attribute [tex_coordinates] AnalysisDefs.Space.coordinates

latex_pp_const_rule AnalysisDefs.Space.coordinates := pure <| atom "\\operatorname{coordinates}"
latex_pp_app_rules (const := AnalysisDefs.CoordinateTuple)
  | f, a => do
    let some reduced ← withTransparency .all <| unfoldDefinition? (mkAppN f a) | failure
    latexPP reduced

-- Localization is an ordinary quantifier, not an opaque formula leaf.
@[print_structural_expansion] def analysisStructuralExpansion : LeanPrint.StructuralExpansionCallback := fun e => do
  let e := e.headBeta
  unless e.getAppFn.isConstOf ``AnalysisDefs.Analysis.OnCompacts do return none
  let some body ← Lean.Meta.unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (← Lean.Core.betaReduce body)
