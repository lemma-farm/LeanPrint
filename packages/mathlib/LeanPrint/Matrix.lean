import LeanPrint.Mathematics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Mathematical presentation of matrices and their Euclidean action. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

/-- Recognize an application of a bundled equivalence or linear map without
unfolding its implementation. -/
private def bundledApplication? (e : Expr) : Option (Expr × Expr) := do
  let args := e.getAppArgs
  guard (args.size ≥ 2)
  guard (e.getAppFn.isConstOf ``DFunLike.coe || e.getAppFn.isConstOf ``Equiv.toFun)
  return (args[args.size - 2]!, args.back!)

/-- The matrix underlying its linear action on Euclidean coordinates. -/
private def euclideanMatrix? (e : Expr) : Option Expr := do
  let (conversion, matrix) ← bundledApplication? e
  guard (conversion.getAppFn.isConstOf ``Matrix.toEuclideanLin)
  return matrix

/-- Matrix-vector multiplication binds like ordinary multiplication. -/
private def matrixVectorProduct (matrix vector : Expr) : LatexPrinterM LatexData := do
  return (← latexPP matrix).protectRight 70 ++ LatexData.nonAssocOp "\\," 70 ++
    (← latexPP vector).protectLeft 70

/-- A Euclidean array-valued field can be displayed as its indexed coordinate
functions. Only the last, independent field argument becomes a dot; dependent
indices and coordinate functions keep their ordinary lambda presentation. -/
latex_pp_rules (kind := lam)
  | .lam _ fieldType body _ => do
    let some args := cargs? body ``WithLp.toLp | failure
    guard (args.size == 3)
    guard (← isDefEq args[0]! (← mkNumeral (← inferType args[0]!) 2))
    let .lam indexName indexType (.app coordinate (.bvar 1)) indexInfo := args.back! | failure
    guard (!indexType.hasLooseBVars && !coordinate.hasLooseBVar 1)
    let coordinates := Expr.lam indexName indexType coordinate indexInfo
    withBindingBodyUnusedName coordinates fun name function => do
      withLocalDeclD `_section fieldType fun x => do
        let env := views.addEntry (← getEnv) (`localName ++ x.fvarId!.name,
          {kind := "symbol", tex := "\\cdot"})
        let dotted ← withEnv env <| latexPP (.app function x)
        return dotted.parens.sub
          (atomTex tex!"{← displayIdentifier name}\\in {← textOf indexType}")

/-- Preserve the index domains and both binders of an entrywise matrix. -/
private def matrixEntries (entries : Expr) : LatexPrinterM LatexData := do
  let rows ← whnf (← inferType entries)
  withBindingBodyUnusedName' entries `i fun i columns => do
    let cols ← whnf (← inferType columns)
    withBindingBodyUnusedName' columns `j fun j entry => do
      let indices := tex!"{← renderBinderName i}\\in {← textOf rows.bindingDomain!},\\;{← renderBinderName j}\\in {← textOf cols.bindingDomain!}"
      return (← latexPP entry).parens.sub (atomTex indices)

latex_pp_rules (kind := lam)
  | .lam _ domain body _ =>
    unarySection domain body [``Matrix.trace, ``Norm.norm, ``Inv.inv, ``Neg.neg]

/-- Follow reducible type aliases without reducing Matrix to its function
implementation. Opaque definitions and arbitrary functions are not matrices. -/
private def matrixTypeArgs? (type : Expr) (fuel : Nat := 16) : MetaM (Option (Array Expr)) := do
  let type := type.consumeMData
  if let some args := cargs? type ``Matrix then return some args
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let some expanded ← withTransparency .reducible <| unfoldDefinition? type | return none
    matrixTypeArgs? (← Core.betaReduce expanded) fuel

/-- The identity matrix keeps its index set; finite standard indices use I_n. -/
private def matrixIdentity (type : Expr) (explicitScalar : Bool := false) : LatexPrinterM LatexData := do
  let some args ← matrixTypeArgs? type | failure
  guard (args.size == 3 && (← isDefEq args[0]! args[1]!))
  let index := args[0]!
  let label ← if let some fs := cargs? index ``Fin then latexPP fs[0]!
    else latexPP index
  let identity := (atom "I").sub label
  if explicitScalar then return applied identity (← latexPP args[2]!)
  return identity

latex_pp_app_rules (const := OfNat.ofNat)
  | _, #[type, numeral, _] => do
    guard (numeral.rawNatLit? == some 1)
    matrixIdentity type

/-- An explicitly typed identity records its scalar field in I_n(K), so the
source annotation remains visible without repeating the square matrix type. -/
latex_pp_rules (kind := mdata)
  | .mdata md e => do
    guard (md.getBool `LeanPrint.explicitType false)
    let some args := cargs? e.consumeMData ``OfNat.ofNat | failure
    guard (args.size == 3 && args[1]!.rawNatLit? == some 1)
    matrixIdentity args[0]! (explicitScalar := true)

@[latex_pp_app any] def matrixApplication : LatexAppPrinter := fun f raw ks => do
  let expression := mkAppN f raw
  if let some (map, vector) := bundledApplication? expression then
    if let some matrix := euclideanMatrix? map then
      return ← matrixVectorProduct matrix vector
    if map.getAppFn.isConstOf ``Matrix.of then
      return ← matrixEntries vector
  if let some matrix := euclideanMatrix? expression then
    return ← latexPP matrix
  let .const name _ := f | failure
  let args ← explicitArgs raw ks
  match name, args with
  | ``Matrix, #[rows, cols, scalar] =>
    if let some rs := cargs? rows ``Fin then
      if let some cs := cargs? cols ``Fin then
        return (← latexPP scalar).sup
          (LatexData.intercalate "\\times " #[← latexPP rs[0]!, ← latexPP cs[0]!])
    return (← latexPP scalar).sup
      (LatexData.intercalate "\\times " #[← latexPP rows, ← latexPP cols])
  | ``Matrix.mulVec, #[matrix, vector] => matrixVectorProduct matrix vector
  | ``WithLp.ofLp, #[value] => latexPP value
  | ``Matrix.trace, #[matrix] =>
    return applied (atom "\\operatorname{tr}") (← latexPP matrix)
  | ``Matrix.IsHermitian, #[matrix] =>
    return rowTex tex!"{← textOf matrix}\\text\{ is Hermitian}"
  | ``Matrix.PosDef, #[matrix] =>
    return rowTex tex!"{← textOf matrix}\\text\{ is positive definite}"
  | ``Matrix.of, #[] => return atom "\\operatorname{Mat}"
  | ``Matrix.of, #[entries] =>
    return ← matrixEntries entries
  | ``Matrix.toEuclideanLin, #[] => return atom "\\operatorname{Lin}"
  | ``Matrix.toEuclideanLin, #[matrix] => latexPP matrix
  | ``Matrix.toEuclideanLin, #[matrix, vector] => matrixVectorProduct matrix vector
  -- `toLp` changes only the normed-space type, not the coordinate values.
  | ``WithLp.toLp, #[_, value] => latexPP value
  | _, _ => failure


end MathPresentation
