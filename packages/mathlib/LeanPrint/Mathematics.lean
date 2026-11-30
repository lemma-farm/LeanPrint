import Mathlib.Tactic.Positivity
import LeanTeX.Builtins
import LeanPrint.Registry
import LeanPrint.LocalNames
import LeanPrint.Notation
import LeanPrint.Records
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open Lean Meta LeanTeX LeanPrint

attribute [latex_pp app] LeanPrint.declarationApplication

namespace MathPresentation

/- These dictionaries are resolved while the presentation profile is built,
before a consumer can introduce another Real or Complex instance. They specify
the concrete operations depicted by bars and the Real scalar dot. -/
@[instance_reducible] private noncomputable def canonicalRealNorm : Norm ℝ := inferInstance
@[instance_reducible] private noncomputable def canonicalComplexNorm : Norm ℂ := inferInstance
@[instance_reducible] private noncomputable def canonicalRealENorm : ENorm ℝ := inferInstance
@[instance_reducible] private noncomputable def canonicalComplexENorm : ENorm ℂ := inferInstance
@[instance_reducible] private noncomputable def canonicalRealInner : Inner ℝ ℝ := inferInstance
@[instance_reducible] private noncomputable def canonicalRealLT : LT ℝ := inferInstance
@[instance_reducible] private noncomputable def canonicalRealZero : ℝ := 0
@[instance_reducible] private noncomputable def canonicalRealLE : LE ℝ := inferInstance
@[instance_reducible] private def canonicalNatLT : LT ℕ := inferInstance
@[instance_reducible] private def canonicalNatLE : LE ℕ := inferInstance
@[instance_reducible] private noncomputable def canonicalRealOfNat (n : ℕ) : OfNat ℝ n := inferInstance
@[instance_reducible] private def canonicalNatOfNat (n : ℕ) : OfNat ℕ n := inferInstance

private def matchesCanonicalInstance (candidate canonical : Expr) : MetaM Bool :=
  withoutModifyingState do
    try isDefEq candidate canonical
    catch _ => return false

/-- The concrete bars convention has a fixed operation; a consumer's later
instance declaration must not silently redefine it. Generic carrier norms are
still governed by the current mathematical context. -/
def canonicalNormPresentationInstance (operation : Name) (carrier candidate : Expr) : MetaM Bool := do
  let carrier ← whnf carrier
  let canonical? :=
    if operation == ``Norm.norm then
      if carrier.isConstOf ``Real then some (mkConst ``canonicalRealNorm)
      else if carrier.isConstOf ``Complex then some (mkConst ``canonicalComplexNorm)
      else none
    else if operation == ``ENorm.enorm then
      if carrier.isConstOf ``Real then some (mkConst ``canonicalRealENorm)
      else if carrier.isConstOf ``Complex then some (mkConst ``canonicalComplexENorm)
      else none
    else none
  match canonical? with
  | some canonical => matchesCanonicalInstance candidate canonical
  | none => return true

def concreteRealInner (raw : Array Expr) : MetaM Bool := do
  if raw.size < 3 then return false
  let scalar ← whnf raw[0]!
  let carrier ← whnf raw[1]!
  return scalar.isConstOf ``Real && carrier.isConstOf ``Real

def canonicalInnerPresentationInstance (raw : Array Expr) : MetaM Bool := do
  unless ← concreteRealInner raw do return true
  matchesCanonicalInstance raw[2]! (mkConst ``canonicalRealInner)

/-- The finite ordinal, with its actual zero-based Lean indexing. -/
latex_pp_app_rules (const := Fin)
  | _, #[n] => do
    let size? := n.rawNatLit? <|> do
      let #[ty, literal, inst] ← cargs? n ``OfNat.ofNat | none
      guard (ty.isConstOf ``Nat && inst == mkApp (mkConst ``instOfNatNat) literal)
      literal.rawNatLit?
    if let some size := size? then
      if size == 0 then return atom "\\varnothing"
      if size == 1 then return atom "\\{0\\}"
      return atom ("\\{0,\\ldots," ++ toString (size - 1) ++ "\\}")
    -- This is an integer enumeration endpoint, not truncated Nat subtraction;
    -- as usual, the increasing range is empty when its endpoint is negative.
    let endpoint := (← latexPP n).protectRight 66 |>.render.1
    return atomTex ("\\{0,\\ldots," ++ endpoint ++ " - 1\\}")

/-- A finite tuple index is a Cartesian power, with the same zero-based
coordinates as `Fin`. Dependent functions keep their original domain. -/
private def summationDomain (type : Expr) : LatexPrinterM Tex := do
  if let .forallE _ source target _ := type.consumeMData then
    if !target.hasLooseBVars then
      if let some #[dimension] := cargs? source.consumeMData ``Fin then
        if let some #[_] := cargs? target.consumeMData ``Fin then
          return tex!"{← textOf target}^\{{← textOf dimension}}"
  textOf type

/-- Shared layout for a finite sum or average. Atomic summands already carry
their own grouping; other expressions retain brackets to mark the scope. -/
def finiteSumPresentation (symbol : String) (s g : Expr) : LatexPrinterM LatexData := do
  let ty ← whnf (← inferType g)
  withBindingBodyUnusedName' g `i fun name body => do
    let domain ← if s.consumeMData.getAppFn.isConstOf ``Finset.univ then
      summationDomain ty.bindingDomain!
    else textOf s
    let summand ← latexPP body
    let content := match summand with
      | .Atom .. => summand.render.1
      | _ => summand.brackets.render.1
    let mut bound : Tex := (← renderBinderName name) ++ "\\in " ++ domain
    if let some interval := cargs? s.consumeMData ``Finset.Icc then
      if interval.size ≥ 2 then
        let lo := interval[interval.size - 2]!
        let hi := interval.back!
        let canonical ← mkAppM ``Finset.Icc #[lo, hi]
        if ← (withoutModifyingState (isDefEq s canonical) : MetaM Bool) then
          bound := (← textOf lo) ++ "\\leq " ++ (← renderBinderName name) ++ "\\leq " ++ (← textOf hi)
    return .Row tex!"{symbol}_\{{bound}}\\,{content}"
      (.NonAssoc 65) (.NonAssoc 65) 2

def identifier (n : Name) : String := Id.run do
  let s := n.simpMacroScopes.toString false
  -- `λ` is Lean syntax, so `lam` is the conventional writable binder name.
  if s == "lam" then return "\\lambda"
  let t := s.toLatex.replace "ₓ" "_{x}" |>.replace "ₜ" "_{t}" |>.replace "ᵣ" "_{r}"
  let base := String.ofList (s.toList.takeWhile (fun c => c.isAlpha || isLetterLike c))
  -- Keep the existing rendered suffix: re-escaping a leading underscore would
  -- turn an index into a literal underscore. Greek prefixes can expand in TeX.
  let text := if base.length > 1 then
      "\\operatorname{" ++ base.toLatexChars ++ "}" ++ (t.drop base.toLatexChars.length).toString
    else t
  -- TeX primes are superscripts; group before attaching any further script.
  return if s.contains '\'' then "{" ++ text ++ "}" else text

@[print_name] def mathematicalNamePrinter : NamePrinterCallback := identifier

def previewStyle : CoreM Bool := return (← getOptions).getBool `LeanPrint.previewStyle false

def displayIdentifier (n : Name) : CoreM String := do
  if !(← previewStyle) then return identifier n
  let original := n.simpMacroScopes.toString false
  let plain := (original.dropWhile (· == '_')).toString
  if plain != original && !plain.isEmpty then
    return "\\textcolor{#666666}{" ++ identifier (.mkSimple plain) ++ "}"
  return identifier n

/-- Literal declaration identifiers are upright serif; ASCII underscores stay
literal, rather than silently becoming mathematical subscripts. -/
def literalDeclarationName (n : Name) : String :=
  "\\mathrm{" ++ n.getString!.toLatexChars (fun c =>
    if "\\{}_$%&#".contains c then "\\" ++ String.singleton c else c.toLatex) ++ "}"

def declarationName (n : Name) : CoreM String := do
  if !(← previewStyle) then return literalDeclarationName n
  let original := n.getString!
  let plain := (original.dropWhile (· == '_')).toString
  let shown := if plain.isEmpty then original else plain
  let text := "\\operatorname{" ++ shown.toLatex ++ "}"
  return if shown != original then "\\textcolor{#666666}{" ++ text ++ "}" else text

def applied (f x : LatexData) : LatexData :=
  let rendered := (f.protectRight funAppBP ++ x.parens).render
  .Atom rendered.1 rendered.2 none none

/-- Norm and absolute-value bars follow the same sizing policy as parentheses. -/
def enclosed (left right : String) (body : LatexData) : LatexData :=
  let (text, size) := body.render
  .Atom (wrapDelimiters left right text size) size none none

/- Preserve constructor grouping, flattening only a product's right spine. -/
mutual
partial def patternText (shape : BinderPattern) (components : Array Expr) :
    LatexPrinterM Tex := do
  match shape with
  | .leaf i =>
    if ← isProof components[i]! then return ""
    textOf components[i]!
  | .node .. =>
    return "(" ++ Tex.intercalate "," (← patternParts shape components) ++ ")"

partial def patternParts (shape : BinderPattern) (components : Array Expr) :
    LatexPrinterM (Array Tex) := do
  match shape with
  | .leaf i =>
    if let .fvar id := components[i]! then
      if let some (nested@(.node ``Prod _), fields) := binderPatterns.getState (← getEnv) |>.find? id.name then
        return ← patternParts nested fields
    let text ← patternText shape components
    return if text.plain.isEmpty then #[] else #[text]
  | .node name children =>
    if name == ``Prod && children.size == 2 then
      let first ← patternText children[0]! components
      return #[first] ++ (← patternParts children[1]! components)
    let values ← children.mapM (fun child => patternText child components)
    return values.filter (!·.plain.isEmpty)
end


/-- A single product argument supplies the coordinates in `f(x,y)`. Nested
products retain their own delimiters; we do not recursively flatten tuples. -/
def applicationArguments (args : Array Expr) : LatexPrinterM LatexData := do
  if args.size == 1 then
    if let .fvar id := args[0]! then
      if let some (shape@(.node ``Prod _), fields) := binderPatterns.getState (← getEnv) |>.find? id.name then
        return atomTex (Tex.intercalate "," (← patternParts shape fields))
    if let some ps := cargs? args[0]! ``Prod.mk then
      if ps.size == 4 then
        return LatexData.intercalate "," #[← latexPP ps[2]!, ← latexPP ps[3]!]
  return LatexData.argumentList (← args.mapM latexPP)

/-- A notation that omits a typeclass dictionary is safe only for the instance
selected in the current context. An explicit alternative must remain visible. -/
def ambientPresentationInstance (candidate : Expr) : MetaM Bool :=
  dictionaryMatchesNotationContext candidate

/-- Instances hidden by `explicitArgs` that cannot use ordinary notation. -/
def nonAmbientPresentationInstances (raw : Array Expr) (kinds : Array ParamKind) :
    MetaM (Array Expr) := do
  let mut result := #[]
  for arg in raw, kind in kinds do
    if kind.bInfo.isInstImplicit && !(← isProof arg) &&
        !(← ambientPresentationInstance arg) then
      result := result.push arg
  return result

/-- Distinguish a nonambient operation typographically; the shared printer
attaches its dictionary label after this profile rule returns. -/
def nonAmbientOperation (symbol : String) (args : Array Expr) :
    LatexPrinterM LatexData := do
  if args.isEmpty then return atom symbol
  return applied (atom symbol) (← applicationArguments args)

/-- Parenthesized arguments already delimit an application. In an outer
notation operand, `f(x)` needs no additional enclosing parentheses. -/
@[latex_pp_app any] def betaApplication : LatexAppPrinter := fun f raw _ => do
  guard f.isLambda
  latexPP (mkAppN f raw).headBeta



private def baseVariableNameCore (d : LocalDecl) : CoreM Tex := do
  if let some presentation ← lookupLocalPresentation (`localName ++ d.fvarId.name) then
    return presentation
  if let some v ← lookup (`localName ++ d.fvarId.name) then return v.tex
  let name := d.userName.simpMacroScopes
  return ← displayIdentifier name

def baseVariableName (d : LocalDecl) : LatexPrinterM Tex := do
  profilePrinterM "LeanPrint.baseVariableName" (← getOptions) do
    return ← baseVariableNameCore d

def variableName (id : FVarId) : LatexPrinterM Tex := do
  let printed ← baseVariableName (← id.getDecl)
  let previous ← localNameOrdinal `MathPresentation.variableName
    (fun d => return (← baseVariableNameCore d).plain) id
  return if previous == 0 then printed else "(" ++ printed ++ ")_{" ++ toString previous ++ "}"

@[latex_pp_app fvar] def variableApplication : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  guard (!a.isEmpty)
  let originalType ← inferType f
  let type ← whnf originalType
  if !originalType.getAppFn.isConstOf ``Set then
    if let .forallE _ domain _ info := type then
     if info.isExplicit && (← whnf domain).isConstOf ``Nat then
       let id := f.fvarId!
       let base ← variableName id
       let first := (atomTex ("{" ++ base ++ "}")).sub (← latexPP a[0]!)
       if a.size == 1 then return first
       return applied first (← applicationArguments (a.extract 1 a.size))
  return applied (← latexPP f) (← applicationArguments a)


/-- Fresh presentation index; it never captures an existing Lean variable. -/
def naturalFamilyIndex : MetaM Name := do
  let names := (← getLCtx).foldl (fun acc d => acc.push d.userName) #[]
  let mut name := `n
  let mut ordinal := 0
  while names.contains name do
    ordinal := ordinal + 1
    name := .mkSimple ("n_" ++ toString ordinal)
  return name

/-- Long binder, compact binder, and bare-family spellings share one typed source. -/
def naturalFamilyData (e : Expr) : LatexPrinterM (Option (Tex × Tex × Tex)) := do
  unless e.isFVar || e.isConst do return none
  if e.isConst then
    unless ← isExposed e.constName! do return none
    if let some view ← lookup e.constName! then
      unless view.kind == "symbol" do return none
  let base ← if e.isFVar then variableName e.fvarId! else do
    if let some view ← lookup e.constName! then pure (Tex.text view.tex)
    else pure (Tex.text (← declarationName e.constName!))
  if ← isProof e then return none
  if (← inferType e).getAppFn.isConstOf ``Set then return none
  let .forallE _ domain body info ← whnf (← inferType e) | return none
  unless info.isExplicit && (← whnf domain).isConstOf ``Nat do return none
  let index ← naturalFamilyIndex
  withLocalDeclD index (mkConst ``Nat) fun n => do
    let element := (atomTex ("{" ++ base ++ "}")).sub (← latexPP n)
    let element := element.render.1
    let indexTex ← textOf n
    let codomain ← textOf (body.instantiate1 n)
    let bare := "(" ++ element ++ ")_{" ++ indexTex ++ "\\in\\mathbb{N}}"
    let compact := "(" ++ element ++ " : " ++ codomain ++ ")_{" ++ indexTex ++ "\\in\\mathbb{N}}"
    let long := element ++ " : " ++ codomain ++ "\\text{ for each }" ++ indexTex ++ "\\in\\mathbb{N}"
    return some (long, compact, bare)

latex_pp_const_rule Nat := pure <| atom "\\mathbb{N}"

latex_pp_rules (kind := fvar)
  | e@(.fvar id) => do
    if let some (_, _, bare) ← naturalFamilyData e then return atomTex bare
    return atomTex (← variableName id)

latex_pp_rules (kind := const)
  | .const n levels => do
    if let some value ← presentationExpansion? (.const n levels) then
      return ← latexPP value
    if let some v ← lookup n then
      if v.kind == "symbol" then return atom v.tex
      if v.kind == "template" && v.arity == 0 then
        if v.precedence == 1024 then return atom v.tex
        return (row v.tex).resetBP (.NonAssoc v.precedence) (.NonAssoc v.precedence)
      if v.kind == "template" then
        -- A bare function still needs the template's operands. Show its
        -- actual lambda telescope rather than leaking internal slots.
        let expanded ← etaExpand (.const n levels)
        guard expanded.isLambda
        return ← latexPP expanded
    if let some value ← unnamedTypeAbbreviation? (.const n levels) then
      return ← latexPP value
    if (← isExposed n) then
      if let some (_, _, bare) ← naturalFamilyData (.const n levels) then return atomTex bare
      return atom (← declarationName n)
    if let some name ← recordTypeName? n then return atom name
    return ← defaultLatexPP (.const n levels)

@[latex_pp_app any] def registeredApp : LatexAppPrinter := fun f raw ks => do
  if let some value ← presentationExpansion? (mkAppN f raw) then
    return ← latexPP value
  if let some tex := (inheritedNames.getState (← getEnv))[mkAppN f raw]? then
    return atom tex
  let .const n _ := f | failure
  if (← isExposed n) && (← lookup n).isNone then
    let type ← whnf (← inferType f)
    if let .forallE _ domain _ info := type then
      if info.isExplicit && (← whnf domain).isConstOf ``Nat then
        let args ← explicitArgs raw ks
        if !args.isEmpty then
          let first := (atom ("{" ++ (← declarationName n) ++ "}")).sub (← latexPP args[0]!)
          if args.size == 1 then return first
          return applied first (← applicationArguments (args.extract 1 args.size))
  if let some value ← unnamedTypeAbbreviation? (mkAppN f raw) then
    return ← latexPP value
  if let some v ← lookup n then
    if v.kind == "template" then
      return ← renderTemplateApplication v f raw ks
  if (← lookup n).isNone then
    if let some info ← getCoeFnInfo? n then
      if raw.size == info.numArgs then return ← latexPP raw[info.coercee]!
  if let some pi := (← getEnv).getProjectionFnInfo? n then
    guard (!pi.fromClass && raw.size > pi.numParams)
    let ctor ← getConstInfoCtor pi.ctorName
    let fields := getStructureFields (← getEnv) ctor.induct
    let some field := fields[pi.i]? | failure
    guard (ks.size ≥ raw.size)
    let receiver ← parentReceiver raw[pi.numParams]!
    if (isSubobjectField? (← getEnv) ctor.induct field).isSome then
      -- A parent record used as a record remains explicitly a parent projection.
      return applied (atomTex ("\\operatorname{" ++ field.toString ++ "}")) (← latexPP receiver)
    let name := (← lookup n).map (·.tex) |>.getD (identifier field)
    let shownReceiver ← latexPP receiver
    -- A compound receiver belongs in the argument list, not in an unbreakable
    -- subscript. Keep the familiar field subscript for a simple record value.
    let result := if receiver.getAppArgs.size > 1 then
        applied (atom name) shownReceiver
      else
        -- A declaration-owned symbol may already contain TeX scripts.
        -- Group that symbol before adding the record receiver's index.
        let base := if name.contains '_' || name.contains '^' || name.contains '\'' then
            "{" ++ name ++ "}" else name
        (atom base).sub shownReceiver
    let mut args := #[]
    for i in [pi.numParams + 1:raw.size] do
      if ks[i]!.bInfo.isExplicit && !(← isProof raw[i]!) then
        args := args.push raw[i]!
    if args.isEmpty then return result
    return applied result (← applicationArguments args)
  let patterns := binderPatterns.getState (← getEnv)
  if !patterns.isEmpty then
    let a ← explicitArgs raw ks
    if a.size == 1 then
      if let .fvar id := a[0]! then
        if patterns.contains id.name then
          if let some view ← lookup n then
            if view.kind == "symbol" then
              return applied (atom view.tex) (← applicationArguments a)
          if (← isExposed n) then
            return applied (atom (← declarationName n)) (← applicationArguments a)
  if (← previewStyle) && (← isExposed n) && (← lookup n).isNone then
    let mut result := atom (← declarationName n)
    for arg in raw, k in ks do
      if k.bInfo.isExplicit && !(← isProof arg) then
        result := result ++ "\\enspace " ++ (← latexPP arg).protect funAppBP
    return result.resetBP (.NonAssoc funAppBP) (.NonAssoc funAppBP)
  if (← lookup n).isNone then
    if let .ctorInfo constructor ← getConstInfo n then
      if (getStructureInfo? (← getEnv) constructor.induct).isSome &&
          !isClass (← getEnv) constructor.induct && raw.size == constructor.numParams + constructor.numFields then
        let fields := getStructureFields (← getEnv) constructor.induct
        let mut entries : Array (Tex × Tex × Bool) := #[]
        for field in fields, arg in raw.extract constructor.numParams raw.size do
          unless ← isProof arg do
            entries := entries.push
              (identifier field ++ ":=", ← textOf arg, arg.consumeMData.isLambda)
        let type ← inferType (mkAppN f raw)
        let rows := entries.map fun (caption, value, function) =>
          -- A function field has its own binder/header. Keep its ordinary
          -- printer result intact and give it a row after the field caption.
          caption ++ (if entries.size ≥ 2 && function then "\\\\&\\quad " else "") ++ value
        let contents := if entries.size < 2 then Tex.intercalate ",\\;" rows
          else "\\begin{aligned}&" ++ Tex.intercalate ",\\\\&" rows ++ "\\end{aligned}"
        return rowTex ("\\left\\langle " ++ contents ++
          "\\right\\rangle_{" ++ (← textOf type) ++ "}")
  if let some name ← recordTypeName? n then
    return applied (atom name) (← applicationArguments (← recordTypeArguments raw ks))
  failure

/-- Preserve the left additive spine without reassociation. A right-nested
subtraction stays one protected operand, and nonambient dictionaries keep their
ordinary qualified printer instead of being absorbed into a layout. -/
partial def additiveRows (e : Expr) : LatexPrinterM (Array Tex) := do
  -- An explicit annotation or source notation owns its typography.
  if e.isMData then return #[← textOf e]
  let expression := e.consumeMData
  let name := expression.getAppFn.constName?.getD .anonymous
  let args := expression.getAppArgs
  if (name == ``HAdd.hAdd || name == ``HSub.hSub) && args.size == 6 then
    if (← lookup name).isSome then return #[← textOf e]
    if ← hasMatchingNotation expression then
      return #[← textOf e]
    if ← dictionaryMatchesNotationContext args[3]! then
      let rows ← additiveRows args[4]!
      let operator ← withReference expression (atom (if name == ``HAdd.hAdd then "+" else "-"))
      let right ← latexPP args[5]!
      return rows.push ("{}" ++ operator.render.1 ++ (right.protectLeft 65).render.1)
  return #[← textOf e]

/-- A multi-term numerator has natural additive row boundaries. Smaller and
nested fractions keep the standard printer's fraction/slash policy. -/
latex_pp_app_rules (const := HDiv.hDiv)
  | _, #[_, _, _, dictionary, numerator, denominator] => do
    guard ((← read).smallness < 2)
    guard (← dictionaryMatchesNotationContext dictionary)
    let rows ← additiveRows numerator
    guard (rows.size ≥ 3)
    let top := atomTex ("\\begin{aligned}&" ++ Tex.intercalate "\\\\&" rows ++ "\\end{aligned}")
    let bottom ← withExtraSmallness 1 <| latexPP denominator
    return LatexData.frac top bottom

/-- A local definition stays a local definition; its name is the Lean binder name. -/
latex_pp_rules (kind := letE)
  | .letE n t v b _ => do
    let value ← textOf v
    let n ← getUnusedName n b
    -- Presentation retains the defining value even for nondependent source lets.
    withLetDecl n t v fun x => do
      return rowTex tex!"\\begin\{aligned}[t]&\\text\{let }{← textOf x}:={value}\\\\&\\text\{in }{← textOf (b.instantiate1 x)}\\end\{aligned}"

@[latex_pp_app any] def recordLetApp : LatexAppPrinter := fun f raw _ => do
  let some m ← recordMatch? (mkAppN f raw) | failure
  withRecordFields m fun bound body => do
    let mut bindings : Array Tex := #[]
    for (x, value, _) in bound do
      unless ← isProof x do
        bindings := bindings.push (tex!"{← textOf x}:={← textOf value}")
    return rowTex ("\\text{let }" ++ Tex.intercalate ",\\;" bindings ++
      "\\text{ in }" ++ (← textOf body))

/-- Reused from Lean View: the fixed coordinate and function must be independent
of the bound variable. A diagonal or dependent section keeps an explicit binder. -/
latex_pp_rules (kind := lam)
  | .lam _ _ (.app g pair) _ => do
    let some ps := cargs? pair ``Prod.mk | failure
    guard (ps.size == 4 && !g.hasLooseBVars)
    if ps[2]! == .bvar 0 && !ps[3]!.hasLooseBVars then
      return applied (← latexPP g) (LatexData.intercalate "," #[atom "\\cdot", ← latexPP ps[3]!])
    if ps[3]! == .bvar 0 && !ps[2]!.hasLooseBVars then
      return applied (← latexPP g) (LatexData.intercalate "," #[← latexPP ps[2]!, atom "\\cdot"])
    failure

/-- Dot sections for a single function evaluation beneath explicit unary operations.
Repeated variables, dependent arguments, and arbitrary compositions keep a lambda. -/
private partial def isUnarySection (operators : List Name) (e : Expr) (wrapped : Bool) : Bool := Id.run do
  if let .app g (.bvar 0) := e then
    if !g.hasLooseBVars && wrapped then return true
  let args := e.getAppArgs
  let .const head _ := e.getAppFn | return false
  -- A scalar action is a section only when exactly one value operand varies.
  -- In particular, `f x • g x` must keep its explicit lambda.
  if head == ``HSMul.hSMul && args.size ≥ 2 then
    let parameters := args.extract 0 (args.size - 2)
    unless parameters.all (fun a => !a.hasLooseBVars) do return false
    let left := args[args.size - 2]!
    let right := args.back!
    if !left.hasLooseBVars then return isUnarySection operators right true
    if !right.hasLooseBVars then return isUnarySection operators left true
    return false
  unless operators.contains head && !args.isEmpty do return false
  unless (args.pop).all (fun a => !a.hasLooseBVars) do return false
  return isUnarySection operators args.back! true

def unarySection (domain body : Expr) (operators : List Name) : LatexPrinterM LatexData := do
  guard (isUnarySection operators body false)
  withLocalDeclD `_section domain fun x => do
    let env := views.addEntry (← getEnv) (`localName ++ x.fvarId!.name,
      {kind := "symbol", tex := "\\cdot"})
    withEnv env <| latexPP (body.instantiate1 x)

latex_pp_rules (kind := lam)
  | .lam _ domain body _ => unarySection domain body [``Norm.norm, ``Inv.inv, ``Neg.neg]

/-- Consecutive extrema of the same kind share a stacked binder, retaining every
constraint in order. A proof used by the objective retains its own name. -/
partial def constrainedExtremum (op : Name) (g : Expr) (bounds : Array Tex := #[]) :
    LatexPrinterM LatexData := do
  let g ← ensureLam g (some `w)
  let ty ← whnf (← inferType g)
  let proofBinder ← isProp ty.bindingDomain!
  withBindingBodyUnusedName' g `w fun name body => do
    let bound ← if proofBinder && !g.bindingBody!.hasLooseBVar 0 then textOf ty.bindingDomain!
      else if proofBinder then pure tex!"{← renderBinderName name} : {← textOf ty.bindingDomain!}"
      else pure tex!"{← renderBinderName name}\\in {← textOf ty.bindingDomain!}"
    let bounds := bounds.push bound
    if let some args := cargs? body op then
      return ← constrainedExtremum op args.back! bounds
    let symbol := if op == ``iInf then "\\inf" else "\\sup"
    let sub := if bounds.size == 1 then bounds[0]!
      else "\\substack{" ++ Tex.intercalate "\\\\" bounds ++ "}"
    let pp ← latexPP body
    let operand := if pp.lbp.isSafe 66 && pp.rbp.isSafe 66 then pp.render.1
      else "\\Bigl[" ++ pp.render.1 ++ "\\Bigr]"
    return .Row (symbol ++ "_{" ++ sub ++ "} " ++ operand)
      (.NonAssoc 65) (.NonAssoc 65) (max 1 pp.render.2)

/-- A mathematical predicate's physical layout. Scope is explicit in the tree;
no connective is recovered from TeX, and opaque alternatives stay indivisible. -/
inductive PredicateLayout where
  | leaf (tex : Tex)
  | conjunction (parts : Array PredicateLayout)
  | scope (header : Tex) (body : PredicateLayout)
  | implication (premise body : PredicateLayout)

namespace PredicateLayout

/-- Multiline conditions need their own width instead of sharing the set header.
A single quantifier over one leaf is rendered inline and needs no extra row. -/
def needsSeparateHeader : PredicateLayout → Bool
  | .leaf _ | .scope _ (.leaf _) => false
  | .conjunction _ | .scope _ _ | .implication _ _ => true

private def aligned (rows : Array Tex) : Tex :=
  "\\begin{aligned}&" ++ Tex.intercalate "\\\\&" rows ++ "\\end{aligned}"

/-- Each scope encloses its complete continuation. In particular, conjunctions
below an implication stay below it, and sibling conditions stay outside it. -/
partial def render : PredicateLayout → Tex
  | .leaf tex => tex
  | .conjunction parts =>
    aligned (parts.mapIdx fun i part =>
      (if i == 0 then ("" : Tex) else "{}\\land ") ++ part.render)
  | .scope header (.leaf tex) => header ++ "\\;" ++ tex
  | .scope header body =>
    aligned #[header, "\\quad\\left[" ++ body.render ++ "\\right]"]
  | .implication premise body =>
    aligned #["\\left(" ++ premise.render ++ "\\right)\\implies",
      "\\quad\\left[" ++ body.render ++ "\\right]"]

end PredicateLayout

/-- Physical set-builder projection, shared by predicate and indexed-image
printers. The caller provides already scoped, structured mathematical leaves. -/
def setComprehensionTex (element conditions : Tex) (stacked : Bool := false) : Tex :=
  if stacked then
    -- Center the interior on the math axis so scalable braces do not add empty height.
    "\\left\\{\\begin{aligned}&" ++ element ++
      "\\\\&\\bigm|\\;" ++ conditions ++ "\\end{aligned}\\right\\}"
  else "\\left\\{" ++ element ++ "\\;\\middle|\\;" ++ conditions ++ "\\right\\}"

/-- Open binders in their actual local context and print leaves before leaving
that context. A proof-dependent arrow remains a named universal binder. This
small layout interpreter intentionally does not unfold named predicates or
split conjunctions beneath disjunction or negation. -/
partial def predicateLayout (e : Expr) : LatexPrinterM PredicateLayout := do
  -- Authored presentation owns this entire node, including explicit types and
  -- custom connective notation. Keep it opaque instead of reconstructing it.
  if e.isMData then return .leaf (← textOf e)
  if let some name := e.getAppFn.constName? then
    if (← lookup name).isSome then return .leaf (← textOf e)
  if ← hasMatchingNotation e then
    return .leaf (← textOf e)
  if let .forallE name domain body info := e then
    let name ← getUnusedName name body
    return ← withLocalDecl name info domain fun x => do
      let continuation ← predicateLayout (body.instantiate1 x)
      if (← isProp domain) && !body.hasLooseBVar 0 then
        return .implication (← predicateLayout domain) continuation
      return .scope ("\\forall " ++ (← renderBinding x) ++ ",") continuation
  if let some args := cargs? e ``Exists then
    let pred ← ensureLam args.back! (some `y)
    let name ← getUnusedName pred.bindingName! pred.bindingBody!
    return ← withLocalDecl name pred.binderInfo pred.bindingDomain! fun x => do
      let header := "\\exists " ++ (← renderBinding x) ++ ","
      return .scope header (← predicateLayout (pred.bindingBody!.instantiate1 x))
  if let some args := cargs? e ``And then
    let left ← predicateLayout args[0]!
    let right ← predicateLayout args[1]!
    let parts : PredicateLayout → Array PredicateLayout
      | .conjunction ps => ps
      | other => #[other]
    return .conjunction (parts left ++ parts right)
  let printed ← latexPP e
  -- An opaque disjunction/equivalence used as a conjunction clause must keep
  -- its grouping; its internal conjunctions are never lifted into outer rows.
  let tex := if e.getAppFn.isConstOf ``Or || e.getAppFn.isConstOf ``Iff then
      printed.parens.render.1 else printed.render.1
  return .leaf tex

-- Scalar types and standard relations.
latex_pp_const_rule Real := do
  guard ((← lookup ``Real).isNone)
  pure <| atom "\\mathbb R"
latex_pp_const_rule Complex := do
  guard ((← lookup ``Complex).isNone)
  pure <| atom "\\mathbb C"
latex_pp_const_rule NNReal := do
  guard ((← lookup ``NNReal).isNone)
  pure <| atom "\\mathbb R_{\\geq0}"
latex_pp_const_rule ENNReal := do
  guard ((← lookup ``ENNReal).isNone)
  pure <| atom "[0,\\infty]"
latex_pp_const_rule Real.pi := do
  guard ((← lookup ``Real.pi).isNone)
  pure <| atom "\\pi"
latex_pp_const_rule Filter.atTop := pure <| atom "+\\infty"
latex_pp_const_rule Filter.atBot := pure <| atom "-\\infty"

latex_pp_app_rules (const := LE.le)
  | _, #[ty, _, a, b] => do
    guard (ty.getAppFn.isConstOf ``Set)
    return (← latexPP a).protectRight 50 ++ LatexData.nonAssocOp " \\subseteq " 50 ++
      (← latexPP b).protectLeft 50

/-- Reduce only canonical membership in an explicit set-builder, preserving
named predicate metadata rather than unfolding the predicate itself. -/
private def setBuilderMembership? (e : Expr) : MetaM (Option Expr) := do
  let some raw := cargs? e.consumeMData ``Membership.mem | return none
  unless raw.size == 5 do return none
  let s := raw[3]!.consumeMData
  unless s.getAppFn.isConstOf ``Set.ofPred || s.getAppFn.isConstOf `setOf do return none
  let canonical ← mkAppOptM ``Set.instMembership #[some raw[0]!]
  unless ← isDefEq raw[2]! canonical do return none
  return some (mkApp s.getAppArgs.back! raw[4]!).headBeta

latex_pp_app_rules (const := Membership.mem)
  | f, raw => do
    let some predicate ← setBuilderMembership? (mkAppN f raw) | failure
    latexPP predicate

-- A small prose-friendly adjustment to upstream's conjunction style.
def_latex_binop And " \\wedge " 35 .right

/-- Explain a Euclidean-space alias once, at its defining root. Nested types
retain compact notation, and explicit author views take precedence. -/
def euclideanDefinitionPresentation : DefinitionPresentationCallback := fun e => do
  let some #[scalar, ix] := cargs? e ``EuclideanSpace | return none
  if (← lookup ``EuclideanSpace).isSome then return none
  if let some #[dimension] := cargs? ix ``Fin then
    return some <| rowTex tex!"{← textOf dimension}\\text\{-dimensional Euclidean space over }{← textOf scalar}"
  return some <| rowTex tex!"\\text\{Euclidean space over }{← textOf scalar}\\text\{ indexed by }{← textOf ix}"

/-- A nondependent finite function type is displayed as a Cartesian power.
The type/instance evidence is unchanged; this is the requested display convention. -/
latex_pp_rules (kind := forallE)
  | e@(.forallE _ domain body _) => do
    guard (e.isArrow && !body.hasLooseBVars)
    guard (!(← isProp e))
    let some #[dimension] := cargs? domain ``Fin | failure
    let .sort _ ← whnf (← inferType body) | failure
    return (← latexPP body).toAtom.sup (← latexPP dimension)

/-- Defining a metric copy or a bundled map must expose the structure that
compact notation intentionally leaves implicit at its later uses. -/
@[print_definition_presentation] def mathematicalDefinitionPresentation : DefinitionPresentationCallback := fun expression => do
  if let some #[carrier, exponent, _, _] := cargs? expression ``Metric.Snowflaking then
    if (← lookup ``Metric.Snowflaking).isSome then return none
    if let .some _ ← trySynthInstance (← mkAppM ``Dist #[carrier]) then
      return some <| rowTex tex!"\\bigl({← textOf carrier},\\,d_\{{← textOf carrier}}^\{{← textOf exponent}}\\bigr)\\quad\\text\{(pointwise power of the distance)}"
  let resultType ← inferType expression
  if let some #[source, target, _, _] := cargs? resultType ``Homeomorph then
    return some <| rowTex tex!"\\bigl({← textOf expression} : {← textOf source}\\simeq_\{\\mathrm\{top}}{← textOf target}\\bigr)"
  euclideanDefinitionPresentation expression


@[latex_pp_app any] def basicApp : LatexAppPrinter := fun f raw ks => do
  let .const n _ := f | failure
  match n with
  | ``EuclideanSpace =>
    guard ((← lookup n).isNone)
    let #[scalar, ix] ← explicitArgs raw ks | failure
    if let some #[dimension] := cargs? ix ``Fin then
      return (← latexPP scalar).sup (← latexPP dimension)
    return applied (atom "\\operatorname{Eucl}")
      (LatexData.intercalate ";" #[← latexPP scalar, ← latexPP ix])
  | ``SchwartzMap =>
    let #[x, y] ← explicitArgs raw ks | failure
    return applied (atom "\\mathcal S")
      (LatexData.intercalate ";" #[← latexPP x, ← latexPP y])
  | ``StrictMono =>
    let #[g] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf g}\\text\{ is strictly increasing}"
  | ``Filter =>
    let #[x] ← explicitArgs raw ks | failure
    return applied (atom "\\operatorname{Filter}") (← latexPP x)
  | ``Filter.atTop =>
    let #[] ← explicitArgs raw ks | failure
    return atom "+\\infty"
  | ``Filter.atBot =>
    let #[] ← explicitArgs raw ks | failure
    return atom "-\\infty"
  | ``Top.top =>
    let #[] ← explicitArgs raw ks | failure
    return atom (if raw[0]!.isConstOf ``ENNReal || raw[0]!.isConstOf ``ENat then "\\infty" else "\\top")
  | ``Subtype.val =>
    let args ← explicitArgs raw ks
    guard (!args.isEmpty)
    let value ← latexPP args[0]!
    if args.size == 1 then return value
    return applied value (← applicationArguments (args.extract 1 args.size))
  | ``WithTop.some =>
    let #[x] ← explicitArgs raw ks | failure
    latexPP x
  | ``SetLike.coe =>
    let #[x] ← explicitArgs raw ks | failure
    latexPP x
  | ``TopologicalSpace.Opens =>
    let #[x] ← explicitArgs raw ks | failure
    return atomTex tex!"\\operatorname\{Open}({← textOf x})"
  | ``SProd.sprod =>
    let #[u, v] ← explicitArgs raw ks | failure
    return (← latexPP u).protectRight 60 ++ LatexData.nonAssocOp "\\times " 60 ++ (← latexPP v).protectLeft 60
  | ``Set =>
    let #[x] ← explicitArgs raw ks | failure
    return atomTex tex!"\\mathcal P({← textOf x})"
  -- The universal set is the entire ambient type, including its dimension.
  | ``Set.univ =>
    let #[] ← explicitArgs raw ks | failure
    latexPP raw[0]!
  | ``Set.Elem =>
    let #[u] ← explicitArgs raw ks | failure
    latexPP u
  | ``closure =>
    let #[u] ← explicitArgs raw ks | failure
    return atomTex tex!"\\overline\{{← textOf u}}"
  | ``tsupport =>
    let #[u] ← explicitArgs raw ks | failure
    return atomTex tex!"\\operatorname\{supp}({← textOf u})"
  | ``IsOpen =>
    let #[u] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf u}\\text\{ is open}"
  | ``IsCompact =>
    let #[u] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf u}\\text\{ is compact}"
  | ``Continuous =>
    let #[u] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf u}\\text\{ is continuous}"
  | ``abs =>
    let #[x] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{abs}" #[x]
    return enclosed "\\lvert " "\\rvert" (← latexPP x)
  | ``Real.sqrt =>
    let #[x] ← explicitArgs raw ks | failure
    let (body, size) := (← latexPP x).render
    return .Atom tex!"\\sqrt\{{body}}" (max 1 size) none none
  | ``Real.exp =>
    let #[x] ← explicitArgs raw ks | failure
    return (atom "e").sup (← latexPP x)
  | ``Real.logb =>
    let #[base, x] ← explicitArgs raw ks | failure
    return applied ((atom "\\log").sub (← latexPP base)) (← latexPP x)
  | ``Int.ceil =>
    let #[x] ← explicitArgs raw ks | failure
    guard (← nonAmbientPresentationInstances raw ks).isEmpty
    return enclosed "\\lceil " "\\rceil" (← latexPP x)
  | ``Real.cosh =>
    let #[x] ← explicitArgs raw ks | failure
    return applied (atom "\\cosh") (← latexPP x)
  | ``HSMul.hSMul =>
    let #[a, x] ← explicitArgs raw ks | failure
    return (← latexPP a).protectRight 70 ++ LatexData.nonAssocOp " \\cdot\\allowbreak\\; " 70 ++
      (← latexPP x).protectLeft 70
  | ``Finset.sum =>
    let #[s, g] ← explicitArgs raw ks | failure
    finiteSumPresentation "\\sum" s g
  | ``Finset.card =>
    let #[s] ← explicitArgs raw ks | failure
    return enclosed "\\lvert " "\\rvert" (← latexPP s)
  | ``Finset.Nonempty =>
    let #[s] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf s}\\ne\\varnothing"
  | ``Even =>
    let #[x] ← explicitArgs raw ks | failure
    -- Parity in an arbitrary additive monoid keeps its actual ambient operation.
    guard (← nonAmbientPresentationInstances raw ks).isEmpty
    return rowTex tex!"{← textOf x}\\text\{ is even}"
  | ``Set.Finite.toFinset =>
    -- The finiteness witness changes the representation, not the members.
    -- Preserve it in source evidence; the displayed finite set is the source set.
    guard (raw.size == 3)
    latexPP raw[1]!
  | ``Set.PairwiseDisjoint =>
    let #[s, g] ← explicitArgs raw ks | failure
    guard (← nonAmbientPresentationInstances raw ks).isEmpty
    withBindingBodyUnusedName' g `i fun name body => do
      return rowTex tex!"({← textOf body})_\{{← renderBinderName name}\\in {← textOf s}}\\text\{ are pairwise disjoint}"
  | ``SDiff.sdiff =>
    let #[u, v] ← explicitArgs raw ks | failure
    let type ← whnf (← inferType u)
    -- Set difference is not the notation for arbitrary user-defined SDiff.
    guard ((← inferType u).getAppFn.isConstOf ``Set || type.getAppFn.isConstOf ``Finset)
    guard (← nonAmbientPresentationInstances raw ks).isEmpty
    return (← latexPP u).protectRight 65 ++ LatexData.nonAssocOp " \\setminus " 65 ++
      (← latexPP v).protectLeft 65
  | ``Set.OrdConnected =>
    let #[u] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf u}\\text\{ is order-convex}"
  | ``HasCompactSupport =>
    let #[u] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf u}\\text\{ has compact support}"
  | ``ContDiff =>
    let #[scalar, order, g] ← explicitArgs raw ks | failure
    return rowTex tex!"{← textOf g}\\in C^\{{← textOf order}}_\{{← textOf scalar}}"
  | ``Set.ofPred | `setOf =>
    let #[pred] ← explicitArgs raw ks | failure
    let lam ← ensureLam pred (some `x)
    let n ← getUnusedName lam.bindingName! lam.bindingBody!
    withLocalDecl n lam.binderInfo lam.bindingDomain! fun x =>
      withInitialBinderPatterns (lam.bindingBody!.instantiate1 x) #[x] fun body => do
        let predicate ← predicateLayout body
        return atomTex (setComprehensionTex (← renderBinding x) predicate.render predicate.needsSeparateHeader)
  | ``Prod.fst | ``Prod.snd =>
    let #[z] ← explicitArgs raw ks | failure
    if let some entries := cargs? z.consumeMData ``Prod.mk then
      if entries.size == 4 then return ← latexPP entries[if n == ``Prod.fst then 2 else 3]!
    return atomTex tex!"\\pi_{if n == ``Prod.fst then 1 else 2}({← textOf z})"
  | ``Metric.ball =>
    let #[x, r] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{ball}" #[x, r]
    return atomTex tex!"B_\{{← textOf r}}({← textOf x})"
  | ``Set.Ico =>
    let #[lo, hi] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Ico}" #[lo, hi]
    return atomTex tex!"[{← textOf lo},{← textOf hi})"
  | ``Set.Icc =>
    let #[lo, hi] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Icc}" #[lo, hi]
    return atomTex tex!"[{← textOf lo},{← textOf hi}]"
  | ``Set.Ioc =>
    let #[lo, hi] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Ioc}" #[lo, hi]
    return atomTex tex!"({← textOf lo},{← textOf hi}]"
  | ``Set.Ioo =>
    let #[lo, hi] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Ioo}" #[lo, hi]
    return atomTex tex!"({← textOf lo},{← textOf hi})"
  | ``Set.Ioi =>
    let #[lo] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Ioi}" #[lo]
    return atomTex tex!"({← textOf lo},\\infty)"
  | ``Set.Iio =>
    let #[hi] ← explicitArgs raw ks | failure
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Iio}" #[hi]
    return atomTex tex!"(-\\infty,{← textOf hi})"
  | ``Inv.inv =>
    let #[x] ← explicitArgs raw ks | failure
    return (← latexPP x).sup (atom "-1")
  | _ => failure




/-- Recognize the actual spatial/time slicing expression, including its base point.
Merely seeing a derivative or a lambda is insufficient. -/
def slice? (f pointAt : Expr) (spatial : Bool) : Option (Expr × Expr) := do
  let .lam _ _ b _ := f | none
  let .app g pair := b | none
  let ps ← cargs? pair ``Prod.mk
  guard (ps.size == 4)
  let point ← lastArg? pointAt (if spatial then ``Prod.fst else ``Prod.snd)
  if spatial then
    guard (ps[2]! == .bvar 0 && lastArg? ps[3]! ``Prod.snd == some point)
  else
    guard (ps[3]! == .bvar 0 && lastArg? ps[2]! ``Prod.fst == some point)
  guard (!g.hasLooseBVars)
  return (g, point)

def derivative (symbol : String) (f pointAt : Expr) (spatial := true) : LatexPrinterM LatexData := do
  let some (g, z) := slice? f pointAt spatial | failure
  return applied (atom symbol ++ (← latexPP g)) (← latexPP z)

def tracePair? (e : Expr) : Option (Expr × Expr) := do
  let lin ← lastArg? e ``ContinuousLinearMap.toLinearMap
  let comp ← cargs? lin ``ContinuousLinearMap.comp
  let a := comp[comp.size - 2]!
  let b := comp.back!
  let coe ← cargs? a ``DFunLike.coe
  guard (coe[coe.size - 2]!.getAppFn.isConstOf ``ContinuousLinearMap.adjoint)
  return (coe.back!, b)

/-- Generic finite coordinates retain their actual index. A finite-dimensional
carrier alone does not identify its axes with physical x, y, or z coordinates. -/
def coordinateLabel (i : Expr) : LatexPrinterM LatexData := latexPP i.consumeMData

/-- Cartesian names are used only by operators whose library API explicitly
fixes the ordered Cartesian coordinates. -/
def cartesianCoordinateLabel (i : Expr) : LatexPrinterM LatexData := do
  if let some ns := cargs? (← whnf (← inferType i)) ``Fin then
    if let some d := (← whnf ns[0]!).rawNatLit? then
      if 0 < d && d ≤ 3 then
        let value ← whnf (← mkAppM ``Fin.val #[i])
        if let some k := value.rawNatLit? then
          if k < d then return atom (#["x", "y", "z"][k]!)
  latexPP i

def unitCoordinate? (v : Expr) : MetaM (Option Expr) := do
  let some args := cargs? v ``EuclideanSpace.single | return none
  let i := args[args.size - 2]!
  let a := args.back!
  if ← isDefEq a (← mkNumeral (← inferType a) 1) then return some i
  return none

/-- Familiar repeated subscripts for short Cartesian derivatives; arbitrary
orders and arbitrary coordinate labels use powers. The order is never capped. -/
def partialDerivativeFunction (axis : LatexData) (order : Nat) (g : Expr) : LatexPrinterM LatexData := do
  if order == 0 then return ← latexPP g
  let label := axis.render.1
  let op := if order ≤ 4 && #["x", "y", "z", "t"].contains label.plain then
    (atom "\\partial").sub (atomTex (Tex.intercalate "" (Array.replicate order label)))
  else if order == 1 then (atom "\\partial").sub axis
  else ((atom "\\partial").sub axis).sup (atom (toString order))
  return op ++ " " ++ (← latexPP g).protectLeft funAppBP

def coordinateDifferential (i g z : Expr) : LatexPrinterM LatexData := do
  return applied (← partialDerivativeFunction (← coordinateLabel i) 1 g) (← latexPP z)

def printCoe (a : Array Expr) : LatexPrinterM LatexData := do
  if a.size == 1 then return ← latexPP a[0]!
  guard (a.size == 2)
  let f := a[0]!
  let x := a[1]!
  if let some i ← unitCoordinate? x then
    if let some ds := cargs? f ``fderiv then
      guard (ds[0]!.isConstOf ``Real)
      return ← coordinateDifferential i ds[ds.size - 2]! ds.back!
  if f.getAppFn.isConstOf ``LinearMap.trace then
    -- Trace equals the Hilbert--Schmidt pairing in finite-dimensional real domains.
    -- Mathlib also defines trace outside that setting; do not use this notation there.
    let traceArgs := f.getAppArgs
    guard (traceArgs[0]!.isConstOf ``Real)
    discard <| synthInstance (← mkAppOptM ``FiniteDimensional #[some traceArgs[0]!, some traceArgs[2]!, none, none, none])
    if let some (u, v) := tracePair? x then
      if u == v then
        return atomTex tex!"\\lvert {← textOf u}\\rvert_\{\\mathrm\{HS}}^2"
      return (← latexPP u).protectRight 70 ++ LatexData.nonAssocOp " : " 70 ++ (← latexPP v).protectLeft 70
    if let some d := lastArg? x ``ContinuousLinearMap.toLinearMap then
      if let some ds := cargs? d ``fderiv then
        return ← derivative "\\operatorname{div}_x " ds[ds.size - 2]! ds.back!
  if let some ds := cargs? f ``fderiv then
    if x.rawNatLit? == some 1 || (x.getAppFn.isConstOf ``OfNat.ofNat && x.getAppArgs[1]!.rawNatLit? == some 1) then
      return ← derivative "\\partial_t " ds[ds.size - 2]! ds.back! false
  if let some coe := cargs? f ``DFunLike.coe then
    if coe[coe.size - 2]!.getAppFn.isConstOf ``InnerProductSpace.rankOne then
      return (← latexPP coe.back!).protectRight 70 ++ LatexData.nonAssocOp "\\otimes " 70 ++ (← latexPP x).protectLeft 70
  return applied (← latexPP f) (← applicationArguments #[x])


@[latex_pp_app any] def calculusApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``EuclideanSpace.single, #[i, value] =>
    let basis := (atom "e").sub (← coordinateLabel i)
    if ← isDefEq value (← mkNumeral (← inferType value) 1) then return basis
    return (← latexPP value).protectRight 70 ++ LatexData.nonAssocOp "\\," 70 ++ basis
  | ``WithLp.ofLp, #[x, i] =>
    let euclidean ← mkAppM ``EuclideanSpace #[mkConst ``Real, ← inferType i]
    guard (← isDefEq (← inferType x) euclidean)
    return (← latexPP x).toAtom.sub (← coordinateLabel i)
  | ``DFunLike.coe, _ => printCoe a
  | ``Norm.norm, #[g] | ``ENorm.enorm, #[g] =>
    -- Generic norm notation is only unambiguous for the ambient
    -- instance. An explicitly different instance must remain visible in the
    -- generic application, so two norms on the same carrier do not collapse.
    guard (raw.size >= 2)
    let given := raw[raw.size - 2]!
    let ambient ← ambientPresentationInstance given
    let ty ← whnf (← inferType g)
    let canonical ← canonicalNormPresentationInstance n ty given
    let concrete := ty.isConstOf ``Real || ty.isConstOf ``Complex
    if !canonical || (!ambient && !concrete) then
      let operation := if n == ``Norm.norm then "norm" else "enorm"
      let result := applied (atom ("\\operatorname{" ++ operation ++ "}")) (← latexPP g)
      if ambient then return ← qualifyWithDictionary result given
      return result
    if concrete then
      return enclosed "\\lvert " "\\rvert" (← latexPP g)
    return enclosed "\\lVert " "\\rVert" (← latexPP g)
  | ``Inner.inner, #[scalar, u, v] =>
    guard (scalar.isConstOf ``Real)
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    let canonical ← canonicalInnerPresentationInstance raw
    let concrete ← concreteRealInner raw
    if !canonical || (!nonAmbient.isEmpty && !concrete) then
      let result ← nonAmbientOperation "\\operatorname{inner}" #[u, v]
      if nonAmbient.isEmpty then return ← qualifyWithDictionary result raw[2]!
      return result
    return (← latexPP u).protectRight 70 ++ LatexData.nonAssocOp "\\cdot " 70 ++ (← latexPP v).protectLeft 70
  | ``Inner.inner, #[scalar, u] =>
    guard (scalar.isConstOf ``Real)
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    let canonical ← canonicalInnerPresentationInstance raw
    guard (!nonAmbient.isEmpty || !canonical)
    let result ← nonAmbientOperation "\\operatorname{inner}" #[u]
    if nonAmbient.isEmpty then return ← qualifyWithDictionary result raw[2]!
    return result
  | ``Inner.inner, #[scalar] =>
    guard (scalar.isConstOf ``Real)
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    let canonical ← canonicalInnerPresentationInstance raw
    guard (!nonAmbient.isEmpty || !canonical)
    let result ← nonAmbientOperation "\\operatorname{inner}" #[]
    if nonAmbient.isEmpty then return ← qualifyWithDictionary result raw[2]!
    return result
  | ``fderiv, #[scalar, g, x] =>
    guard (scalar.isConstOf ``Real)
    derivative "D_x " g x <|> pure (applied (atom "D " ++ (← latexPP g)) (← latexPP x))
  | ``gradient, #[g, x] =>
    derivative "\\nabla_x " g x <|> pure (applied (atom "\\nabla " ++ (← latexPP g)) (← latexPP x))
  | ``Laplacian.laplacian, #[g, x] =>
    derivative "\\Delta_x " g x <|> pure (applied (atom "\\Delta " ++ (← latexPP g)) (← latexPP x))
  | ``deriv, #[g] => return (← latexPP g).toAtom.sup (atom "\\prime")
  | ``deriv, #[g, x] => return applied ((← latexPP g).toAtom.sup (atom "\\prime")) (← latexPP x)
  | ``Nat.iterate, #[op, order, g] | ``Nat.iterate, #[op, order, g, _] =>
    guard (op.getAppFn.isConstOf ``deriv)
    let df := (← latexPP g).toAtom.sup (atomTex tex!"({← textOf order})")
    if a.size == 4 then return applied df (← latexPP a[3]!) else return df
  | ``ContinuousLinearMap, #[sigma, x, y] =>
    guard (sigma.getAppFn.isConstOf ``RingHom.id && sigma.getAppArgs[0]!.isConstOf ``Real)
    return atomTex tex!"\\mathcal L({← textOf x},{← textOf y})"
  | _, _ => failure



/-- Domain and measure are tracked separately; non-Lebesgue measures are retained.
Unfold type synonyms one layer at a time, so normalization does not erase
EuclideanSpace into its implementation. Bound alias traversal for live rendering. -/
def euclideanType (ty : Expr) (fuel : Nat := 16) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``Real || ty.getAppFn.isConstOf ``EuclideanSpace then return true
  match fuel with
  | 0 => return false
  | fuel + 1 =>
    if ty.getAppFn.isConstOf ``Prod then
      return ← ty.getAppArgs.allM (fun t => euclideanType t fuel)
    let some reduced ← unfoldDefinition? ty (ignoreTransparency := true) | return false
    euclideanType (← Core.betaReduce reduced) fuel

def isLebesgue (mu : Expr) : MetaM Bool := do
  let mu := mu.consumeMData
  if !mu.getAppFn.isConstOf ``MeasureTheory.MeasureSpace.volume then return false
  euclideanType mu.getAppArgs[0]!

def measureParts (mu : Expr) : Expr × Option Expr :=
  let mu := mu.consumeMData
  if let some xs := cargs? mu ``MeasureTheory.Measure.restrict then (xs[2]!, some xs[3]!)
  else (mu, none)

def ambientDomain (mu : Expr) : LatexPrinterM LatexData := do
  let (base, domain) := measureParts mu
  let d ← match domain with
    | some u => textOf u
    | none => if ← isLebesgue base then textOf base.getAppArgs[0]! else pure ""
  if ← isLebesgue base then return rowTex d
  return rowTex (d ++ (if d.plain.isEmpty then "" else ";") ++ (← textOf base))

/-- A measure is not a domain: retain its ambient type (or restricted set),
and name non-Lebesgue measures explicitly. -/
def aeBinderSuffix (mu : Expr) : LatexPrinterM Tex := do
  let (base, domain) := measureParts mu
  let domain ← match domain with
    | some u => textOf u
    | none => textOf (← inferType base).getAppArgs[0]!
  let measure ← if ← isLebesgue base then pure ("" : Tex)
    else pure tex!"\\text\{ with respect to }{← textOf base}"
  return tex!"\\in {domain}{measure}"

@[print_definition_scope] def mathematicalDefinitionScope : DefinitionScopeCallback := fun e => do
  let some xs := cargs? e ``Set.ofPred | return none
  unless xs.size == 2 do return none
  let printed ← textOf e
  if printed.plain.length < 200 && (printed.plain.splitOn "\\begin{aligned}").length == 1 then
    return none
  return some {
    predicate := xs.back!
    label := "Consists of"
    binderSuffix := ""
    kind := .comprehension }

@[print_predicate_scope] def mathematicalPredicateScope : PredicateScopeCallback := fun e => do
  let some xs := cargs? e ``Filter.Eventually | return none
  unless xs.size == 3 do return none
  let some mu := lastArg? xs.back! ``MeasureTheory.ae | return none
  return some {
    predicate := xs[xs.size - 2]!
    label := "For almost every"
    kind := .universal
    binderSuffix := ← aeBinderSuffix mu }

def restrictedIntegral (mu f : Expr) (symbol : String := "\\int") : LatexPrinterM LatexData := do
  let (base, domain) := measureParts mu
  let productDomain ← do
    if domain.isSome then pure none else
      match cargs? base ``MeasureTheory.Measure.prod with
      | some aa =>
        let (left, _) := measureParts aa[aa.size - 2]!
        let (right, _) := measureParts aa.back!
        if (← isLebesgue left) && (← isLebesgue right) then
          pure (some ((← ambientDomain aa[aa.size - 2]!).render.1 ++ "\\times " ++
            (← ambientDomain aa.back!).render.1))
        else pure none
      | none => pure none
  let f ← ensureLam f (some `x)
  let n ← getUnusedName f.bindingName! f.bindingBody!
  withLocalDeclD n f.bindingDomain! fun x =>
   withInitialBinderPatterns (f.bindingBody!.instantiate1 x) #[x] fun b => do
    let pb ← latexPP b
    let integral ← match domain with
      | some u => pure ((atom symbol).sub (← latexPP u))
      | none => pure (match productDomain with
          | some d => (atom symbol).sub (atomTex d)
          | none => atom symbol)
    let differential ← if productDomain.isSome || (← isLebesgue base) then pure tex!"\\,\\mathrm d{← textOf x}"
      else do
        let point ← textOf x
        pure ("\\,\\mathrm d" ++ ((← latexPP base).protectRight funAppBP).render.1 ++
          (if point.plain.startsWith "(" then point else "(" ++ point ++ ")"))
    -- The differential closes the binder. The integral is an operand without
    -- extra parentheses in a product; powers still parenthesize this Row.
    let body := if pb.lbp.isSafe 66 && pb.rbp.isSafe 66 then pb.render.1
      else "\\bigl[" ++ pb.render.1 ++ "\\bigr]"
    return .Row (integral.render.1 ++ " " ++ body ++ differential) .Infinity .Infinity 2

/-- Render approach to a filter uniformly for limits, extrema, and convergence.
Strict one-sided neighborhoods carry a superscript sign; other restrictions remain
explicit. In particular, a closed half-neighborhood must not become a strict one. -/
def limitApproach (filter : Expr) (name : Tex) (arrow : Tex := "\\to ") : LatexPrinterM Tex := do
  let filter := filter.consumeMData
  if let some center := lastArg? filter ``nhds then
    return tex!"{name}{arrow}{← textOf center}"
  if let some ns := cargs? filter ``nhdsWithin then
    let center := ns[ns.size - 2]!
    let domain := ns.back!
    if lastArg? domain ``Set.Ioi == some center then
      return name ++ arrow ++ ((← latexPP center).sup (atom "+")).render.1
    if lastArg? domain ``Set.Iio == some center then
      return name ++ arrow ++ ((← latexPP center).sup (atom "-")).render.1
    -- Punctured neighborhoods are common enough to deserve x ≠ a.
    if let some excluded := lastArg? domain ``Compl.compl then
      if let some singleton := lastArg? excluded ``Singleton.singleton then
        if singleton == center then
          return tex!"{name}{arrow}{← textOf center},\\;{name}\\ne {← textOf center}"
    return tex!"{name}{arrow}{← textOf center},\\;{name}\\in {← textOf domain}"
  return tex!"{name}{arrow}{← textOf filter}"

/-- A limit operator scopes over its whole operand, including sums and quotients. -/
def limitOperand (body : Expr) : LatexPrinterM Tex := do
  let pp ← latexPP body
  return if pp.lbp.isSafe 66 && pp.rbp.isSafe 66 then pp.render.1
    else "\\bigl[" ++ pp.render.1 ++ "\\bigr]"

/-- Erase a nonnegative-real truncation only with a kernel-checked round trip. -/
def nonnegativeConversion (x : Expr) : MetaM Bool := withoutModifyingState do
  try
    withOptions (fun o => maxHeartbeats.set o 10000) <| withCurrHeartbeats do
      let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]
      let target ← mkAppM ``LE.le #[zero, x]
      let goal ← mkFreshExprMVar target
      let (remaining, _) ← Lean.Elab.Term.TermElabM.run <|
        Lean.Elab.Tactic.run goal.mvarId! do
          Lean.Elab.Tactic.evalTactic (← `(tactic| positivity))
      unless remaining.isEmpty do return false
      let proof ← instantiateMVars goal
      if proof.hasMVar || proof.hasSorry then return false
      let roundTrip ← mkAppM ``ENNReal.toReal_ofReal #[proof]
      checkWithKernel roundTrip
      return true
  catch _ => return false

@[latex_pp_app any] def measureApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``MeasureTheory.IsProbabilityMeasure, #[mu] =>
    return rowTex tex!"{← textOf mu}\\text\{ is a probability measure}"
  | ``MeasureTheory.IsFiniteMeasure, #[mu] =>
    return rowTex tex!"{← textOf mu}\\text\{ is a finite measure}"
  | ``MeasureTheory.Measure.real, #[_, _] =>
    -- Delegate the exact defining expression to the ENNReal conversion policy.
    -- In particular, infinite measures must retain the genuine toReal operation.
    let some value ← unfoldDefinition? (mkAppN f raw) (ignoreTransparency := true) | failure
    latexPP (← Core.betaReduce value)
  | ``MeasureTheory.AEStronglyMeasurable, #[g, mu] =>
    let suffix ← if ← isLebesgue mu then pure ("" : Tex) else pure tex!"\\text\{ with respect to }{← textOf mu}"
    return rowTex tex!"{← textOf g}\\text\{ is a.e. strongly measurable}{suffix}"
  | ``NNReal.toReal, #[x] | ``ENNReal.ofNNReal, #[x] => latexPP x
  | ``ENNReal.ofReal, #[x] =>
    -- Negative inputs still display the genuine truncation.
    if ← nonnegativeConversion x then return ← latexPP x
    return (← latexPP x).parens.sub (atom "+")
  | ``MeasureTheory.integral, #[mu, g] | ``MeasureTheory.lintegral, #[mu, g] => restrictedIntegral mu g
  | ``MeasureTheory.LocallyIntegrableOn, #[g, u, mu] =>
    let suffix ← if ← isLebesgue mu then pure ("" : Tex) else pure (";" ++ (← textOf mu))
    return rowTex tex!"{← textOf g}\\in L^1_\{\\mathrm\{loc}}({← textOf u}{suffix})"
  | ``MeasureTheory.MemLp, #[g, q, mu] =>
    return rowTex tex!"{← textOf g}\\in L^\{{← textOf q}}({(← ambientDomain mu).render.1})"
  | ``MeasureTheory.Integrable, #[g, mu] =>
    let (base, restricted) := measureParts mu
    let domain ← match restricted with
      | some s => textOf s
      | none => textOf (← inferType base).getAppArgs[0]!
    let measure ← if ← isLebesgue base then pure ("" : Tex)
      else pure tex!"\\text\{ with respect to }{← textOf base}"
    return rowTex tex!"{← textOf g}\\text\{ is integrable on }{domain}{measure}"
  | ``MeasureTheory.eLpNorm, #[g, q, mu] =>
    return atomTex tex!"\\|{← textOf g}\\|_\{L^\{{← textOf q}}({(← ambientDomain mu).render.1})}"
  | ``essSup, #[g, mu] =>
    let domain ← ambientDomain mu
    withBindingBodyUnusedName' g `t fun n b => do
      let body ← latexPP b
      return .Row tex!"\\operatorname*\{ess\\,sup}_\{{← renderBinderName n}\\in {domain.render.1}} {← limitOperand b}"
        (.NonAssoc 65) (.NonAssoc 65) (max 1 body.render.2)
  | ``Filter.Eventually, #[g, filter] =>
    let some mu := lastArg? filter ``MeasureTheory.ae | failure
    withBindingBodyUnusedName' g `x fun n b => do
      return rowTex tex!"\\text\{For almost every }{← renderBinderName n} {← aeBinderSuffix mu},\\;\\bigl[{← textOf b}\\bigr]"
  | ``Filter.EventuallyEq, #[filter, g, h] =>
    let some mu := lastArg? filter ``MeasureTheory.ae | failure
    return rowTex tex!"{← textOf g}={← textOf h}\\text\{ a.e. on }{(← ambientDomain mu).render.1}"
  | ``iInf, #[g] | ``iSup, #[g] =>
    constrainedExtremum n g
  | ``Set.domRestrict, #[u, g] => return atomTex tex!"{← textOf g}|_\{{← textOf u}}"
  | ``eHolderNorm, #[gamma, g] =>
    let some xs := cargs? g ``Set.domRestrict | failure
    return atomTex tex!"[{← textOf xs.back!}]_\{C^\{{← textOf gamma}}({← textOf xs[xs.size - 2]!})}"
  | ``Filter.limsup, #[g, filter] | ``Filter.liminf, #[g, filter] =>
    withBindingBodyUnusedName' g `r fun name body => do
      let symbol := if n == ``Filter.limsup then "\\limsup" else "\\liminf"
      let approach ← limitApproach filter (← renderBinderName name)
      return .Row tex!"{symbol}_\{{approach}} {← limitOperand body}"
        (.NonAssoc 65) (.NonAssoc 65) (max 1 (← latexPP body).render.2)
  | ``Filter.Tendsto, #[g, source, target] =>
    withBindingBodyUnusedName' g `t fun name body => do
      let approach ← limitApproach source (← renderBinderName name)
      if let some point := lastArg? target ``nhds then
        return .Row tex!"\\lim_\{{approach}} {← limitOperand body}={← textOf point}" (.NonAssoc 50) (.NonAssoc 50) 2
      -- Directional and arbitrary targets retain their full filter information.
      let arrow := tex!"\\xrightarrow[\{{approach}}]\{} "
      return .Row (← limitApproach target (← limitOperand body) arrow)
        (.NonAssoc 50) (.NonAssoc 50) 2
  | ``nhds, #[x] => return atomTex tex!"\\mathcal N({← textOf x})"
  | ``nhdsWithin, #[x, u] => return atomTex tex!"\\mathcal N_\{{← textOf u}}({← textOf x})"
  | ``MeasureTheory.Measure.hausdorffMeasure, #[d] =>
    return atomTex tex!"\\mathcal H^\{{← textOf d}}_\{{← textOf raw[0]!}}"
  | ``MeasureTheory.Measure.map, #[g, mu] =>
    return (← latexPP g).parens.sub (atom "*") ++ (← latexPP mu)
  | ``Homeomorph.toMeasurableEquiv, #[g] => latexPP g
  | ``Homeomorph.prodCongr, #[g, h] =>
    return (← latexPP g) ++ LatexData.nonAssocOp "\\times " 60 ++ (← latexPP h)
  | ``Homeomorph.refl, #[x] => return atomTex tex!"\\mathrm\{id}_\{{← textOf x}}"
  | _, _ => failure



end MathPresentation

namespace MathPresentation

/-- Flatten conjunctions in their original order, without entering any binder. -/
private partial def conjunctionTerms (e : Expr) : Array Expr :=
  if let some args := cargs? e ``And then
    if args.size == 2 then conjunctionTerms args[0]! ++ conjunctionTerms args[1]!
    else #[e]
  else #[e]

/-- Recognize order comparisons by their elaborated operands and instances. -/
private def comparisonParts? (e : Expr) : Option (Name × Array Expr) := do
  let e := e.consumeMData
  let name ← e.getAppFn.constName?
  guard ([``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains name)
  let args := e.getAppArgs
  guard (args.size == 4)
  if name == ``GE.ge || name == ``GT.gt then
    return (if name == ``GE.ge then ``LE.le else ``LT.lt,
      args.set! 2 args[3]! |>.set! 3 args[2]!)
  return (name, args)

/-- Mixed strict and non-strict comparisons must come from the same preorder.
Do not silently conflate independently supplied relations with the same glyph. -/
private def compatibleComparisons (left right : Name × Array Expr) : MetaM Bool :=
  withoutModifyingState do
    let (ln, la) := left
    let (rn, ra) := right
    unless la[0]! == ra[0]! do return false
    if ln == rn then return ← isDefEq la[1]! ra[1]!
    try
      let order ← synthInstance (← mkAppM ``Preorder #[la[0]!])
      let le ← mkAppOptM ``Preorder.toLE #[some la[0]!, some order]
      let lt ← mkAppOptM ``Preorder.toLT #[some la[0]!, some order]
      return (← isDefEq la[1]! (if ln == ``LE.le then le else lt)) &&
        (← isDefEq ra[1]! (if rn == ``LE.le then le else lt))
    catch _ => return false

private def comparisonSymbol (name : Name) (args : Array Expr) : String :=
  if args[0]!.getAppFn.isConstOf ``Set then
    if name == ``LE.le then " \\subseteq " else " \\subsetneq "
  else if name == ``LE.le then " \\leq " else " < "

private def comparisonFormula (name : Name) (args : Array Expr) : LatexPrinterM LatexData := do
  return (← latexPP args[2]!).protectRight 50 ++
    LatexData.nonAssocOp (comparisonSymbol name args) 50 ++ (← latexPP args[3]!).protectLeft 50

/-- Common operands are compared as typed Lean expressions, including the
relation dictionary. A fan is a conjunction, never a transitive chain. -/
private def fanParts? (e : Expr) : LatexPrinterM (Option (Array Expr × Expr × String × Expr)) := do
  if let some a := cargs? e ``Membership.mem then
    if a.size == 5 && (← LeanTeX.dictionaryMatchesNotationContext a[2]!) then
      return some (a.extract 0 4, a[4]!, " \\in ", a[3]!)
  if let some a := cargs? e ``Eq then
    if a.size == 3 && !a[0]!.isProp && !a[0]!.isConstOf ``Bool && !a[0]!.getAppFn.isConstOf ``Option then
      return some (#[mkConst ``Eq, a[0]!], a[1]!, " = ", a[2]!)
  if let some (n, a) := comparisonParts? e then
    unless ← LeanTeX.dictionaryMatchesNotationContext a[1]! do return none
    return some (#[mkConst n, a[0]!, a[1]!], a[2]!, comparisonSymbol n a, a[3]!)
  return none

private def fanSequence (e : Expr) : LatexPrinterM (Option (Array SequencePresentation)) := do
  let terms := conjunctionTerms e
  if terms.size < 2 then return none
  let mut groups := #[]
  let mut i := 0
  let mut combined := false
  while i < terms.size do
    let some (key, left, symbol, right) ← fanParts? terms[i]! | do
      groups := groups.push {sources := #[terms[i]!], printed := atom ""}
      i := i + 1
      continue
    let mut side : Option Bool := none
    let mut operands := #[]
    let mut j := i + 1
    while j < terms.size do
      let some (nextKey, l, sym, r) ← fanParts? terms[j]! | break
      unless key == nextKey && symbol == sym do break
      let sameLeft := l == left
      let sameRight := r == right
      let keepLeft := side.getD sameLeft
      unless (if keepLeft then sameLeft else sameRight) do break
      -- Membership groups only their elements; never compress different sets.
      if symbol == " \\in " && keepLeft then break
      if side.isNone then
        side := some keepLeft
        operands := #[if keepLeft then right else left]
      operands := operands.push (if keepLeft then r else l)
      j := j + 1
    if let some keepLeft := side then
      let printedOperands ← operands.mapM fun x => textOf x
      let list := Tex.intercalate ",\\;" printedOperands
      let leftTex ← textOf left
      let rightTex ← textOf right
      let printed := if keepLeft then leftTex ++ symbol ++ list
        else list ++ symbol ++ rightTex
      groups := groups.push {sources := terms.extract i j, printed := atomTex printed}
      combined := true
    else
      groups := groups.push {sources := #[terms[i]!], printed := atom ""}
    i := j
  return if combined then some groups else none

private def comparisonSequence (e : Expr) : LatexPrinterM (Option (Array SequencePresentation)) := do
  let some args := cargs? e ``And | return none
  unless args.size == 2 do return none
  if let some fans ← fanSequence e then return some fans
  let terms := conjunctionTerms e
  let mut groups : Array (Array Expr) := #[]
  let mut current : Array Expr := #[]
  let mut last : Option (Name × Array Expr) := none
  let mut combined := false
  for term in terms do
    let parts := comparisonParts? term
    let extendsChain ← match last, parts with
      | some old@(_, oldArgs), some next@(_, args) =>
        if oldArgs[3]! == args[2]! then compatibleComparisons old next else pure false
      | _, _ => pure false
    if extendsChain then
      current := current.push term
      combined := true
    else
      unless current.isEmpty do groups := groups.push current
      current := #[term]
    last := parts
  unless current.isEmpty do groups := groups.push current
  unless combined do return none
  -- Singleton groups are exported normally; do not render them a second time.
  let rendered ← groups.mapM fun sources => do
    if sources.size == 1 then return {sources, printed := atom "" : SequencePresentation}
    let (firstName, firstArgs) := (comparisonParts? sources[0]!).get!
    let mut printed ← comparisonFormula firstName firstArgs
    for term in sources[1:] do
      let (name, args) := (comparisonParts? term).get!
      printed := printed ++ LatexData.nonAssocOp (comparisonSymbol name args) 50 ++
        (← latexPP args[3]!).protectLeft 50
    return {sources, printed : SequencePresentation}
  return some rendered

@[print_sequence] def mathematicalSequencePresentation : SequencePresentationCallback := comparisonSequence

-- Standard logical layout; the document engine receives roles, not constant names.
print_layout And as "sequence" label "The following hold"
print_layout Or as "alternatives" label "At least one of the following holds"
print_layout Iff as "equivalence" label "The following are equivalent conditions"
print_layout Exists as "binder" label "There exist"

@[latex_pp_app any] def contextApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``NormedAddCommGroup, #[x] => return rowTex tex!"{← textOf x}\\text\{ is a normed additive group}"
  | ``SeminormedAddCommGroup, #[x] => return rowTex tex!"{← textOf x}\\text\{ is a seminormed additive group}"
  | ``NormedSpace, #[k, x] => return rowTex tex!"{← textOf x}\\text\{ is a normed }{← textOf k}\\text\{-vector space}"
  | ``InnerProductSpace, #[k, x] => return rowTex tex!"{← textOf x}\\text\{ is an inner-product space over }{← textOf k}"
  | ``CompleteSpace, #[x] => return rowTex tex!"{← textOf x}\\text\{ is complete}"
  | ``MeasureTheory.MeasureSpace, #[x] => return rowTex tex!"{← textOf x}\\text\{ has a measure }\\mu_\{{← textOf x}}"
  | ``PseudoEMetricSpace, #[x] => return rowTex tex!"{← textOf x}\\text\{ is a pseudo-extended metric space}"
  | ``TopologicalSpace, #[x] => return rowTex tex!"{← textOf x}\\text\{ is a topological space}"
  | ``MeasureTheory.MeasureSpace.volume, #[] =>
    if ← isLebesgue (mkAppN f raw) then return atom "\\mathrm{vol}"
    return atomTex tex!"\\mu_\{{← textOf raw[0]!}}"
  | ``MeasureTheory.Measure, #[x] => return atomTex tex!"\\operatorname\{Measures}({← textOf x})"
  | ``Metric.Snowflaking, #[x, alpha] => return atomTex tex!"\\operatorname\{Snowflake}_\{{← textOf alpha}}({← textOf x})"
  | ``Metric.Snowflaking.homeomorph, #[] =>
    return atomTex tex!"\\mathrm\{id}_\{{← textOf raw[0]!},\\mathrm\{snow}({← textOf raw[1]!})}"
  | ``optParam, #[ty, _] => latexPP ty
  | _, _ => failure

end MathPresentation

-- The solidus stays centered on the summation glyph in each TeX math style.
print_html_macro "\\PrintAverageSum" := "\\operatorname*{\\mathrlap{\\mathchoice{\\mkern6.5mu\\Large/}{\\mkern5mu/}{\\mkern5mu/}{\\mkern5mu/}}\\sum}"
print_html_macro "\\fint" := "\\mathop{\\mathrlap{\\mkern2mu-}\\int}\\nolimits"

-- The generic document writer obtains package and glyph choices here.
print_preamble "\\usepackage{amsmath,amssymb}\n\\newcommand{\\PrintAverageIntegralAux}[2]{\\hbox{\\ooalign{$#1\\int$\\cr\\hfil$#1-\\vphantom{#1\\int}$\\hfil\\cr}}}\n\\providecommand{\\fint}{\\mathop{\\mathpalette\\PrintAverageIntegralAux\\relax}\\nolimits}\n\\newcommand{\\PrintAverageSumAux}[2]{\\vcenter{\\hbox{\\ooalign{\\hfil$#1/$\\hfil\\cr$#1\\sum$\\cr}}}}\n\\newcommand{\\PrintAverageSum}{\\mathop{\\mathpalette\\PrintAverageSumAux\\relax}\\displaylimits}"

open Lean Elab Command in
run_cmd do
  for c in "αβγδεζηθικλμνξπρστφχψωϖΓΔΘΛΣΦΞΠΨΩℵ∞₊₋₁₂₃₄₅₆₇₈₉₀ₐᵢⱼₙₘ".toList do
    let tex := c.toLatex
    LeanPrint.addView (`glyph ++ Name.mkSimple (String.singleton c)) {kind := "glyph", tex := "\\ensuremath{" ++ tex ++ "}"}
open Lean Elab Command in
run_cmd do
  for (c, base) in [('⁰', "0"), ('⁴', "4"), ('⁵', "5"), ('⁶', "6"), ('⁷', "7"),
      ('⁸', "8"), ('⁹', "9"), ('ᵃ', "a"), ('ᵇ', "b"), ('ᶜ', "c"), ('ᵈ', "d"),
      ('ᵉ', "e"), ('ᶠ', "f"), ('ᵍ', "g"), ('ʰ', "h"), ('ⁱ', "i"), ('ʲ', "j"),
      ('ᵏ', "k"), ('ˡ', "l"), ('ᵐ', "m"), ('ⁿ', "n"), ('ᵒ', "o"), ('ᵖ', "p"),
      ('ʳ', "r"), ('ˢ', "s"), ('ᵗ', "t"), ('ᵘ', "u"), ('ᵛ', "v"), ('ʷ', "w"),
      ('ʸ', "y"), ('ᶻ', "z")] do
    LeanPrint.addView (`glyph ++ Name.mkSimple (String.singleton c))
      {kind := "glyph", tex := "\\ensuremath{{}^{" ++ base ++ "}}"}
print_glyph "∆" := "\\ensuremath{\\Delta}"
print_glyph "≠" := "\\ensuremath{\\ne}"
print_glyph "ˣ" := "\\ensuremath{{}^x}"
print_glyph "²" := "\\ensuremath{{}^2}"
print_glyph "¹" := "\\ensuremath{{}^1}"
print_glyph "∂" := "\\ensuremath{\\partial}"
print_glyph "³" := "\\ensuremath{{}^3}"
print_glyph "⁻" := "\\ensuremath{{}^-}"
print_glyph "ᵣ" := "\\ensuremath{{}_r}"
print_glyph "ₓ" := "\\ensuremath{{}_x}"
print_glyph "ₜ" := "\\ensuremath{{}_t}"
print_glyph "⋐" := "\\ensuremath{\\Subset}"
print_glyph "∫" := "\\ensuremath{\\int}"
print_glyph "∇" := "\\ensuremath{\\nabla}"
print_glyph "ℝ" := "\\ensuremath{\\mathbb R}"

namespace MathPresentation
latex_pp_rules (kind := sort)
  | .sort l => do
    match ← normalizeLevel l with
    | .zero => return atom "\\text{Propositions}"
    | .succ _ => return atom "\\text{Sets}"
    | _ => failure
end MathPresentation

namespace MathPresentation

private def bindingPrefix (t : Expr) : LatexPrinterM Tex := do
  if (cargs? t ``SchwartzMap).isSome then
    return (← withReference t (atom "\\text{Schwartz function }")).render.1 ++ " "
  return ""

private def bindingSuffix (t : Expr) : LatexPrinterM Tex := do
  -- Bundled function spaces can introduce their elements in ordinary prose.
  -- Retain both domain and codomain, and the type's optional navigation link.
  if let some xs := cargs? t ``SchwartzMap then
    return " : " ++ (← textOf xs[0]!) ++
      "\\to " ++ (← textOf xs[1]!)
  if let some xs := cargs? t ``Set then
    return "\\subseteq " ++ (← textOf xs[0]!)
  if let .sort l := t.consumeMData then
    match ← normalizeLevel l with
    | .zero => return "\\text{ a proposition}"
    | .succ _ => return "\\text{ a set}"
    | _ => return " : " ++ (← textOf t)
  if ← isProp t then return " : " ++ (← textOf t)
  let ty ← whnf t
  if ty.isForall then return " : " ++ (← textOf t)
  return "\\in " ++ (← textOf t)

def printBinding (x : Expr) : LatexPrinterM Tex := do
  if let some (_, compact, _) ← naturalFamilyData x then return compact
  let t ← inferType x
  return (← bindingPrefix t) ++ (← textOf x) ++ (← bindingSuffix t)

@[print_binding] def mathematicalBindingPrinter : BindingPrinterCallback := printBinding
end MathPresentation

print_glyph "×" := "\\ensuremath{\\times}"
print_glyph "√" := "\\ensuremath{\\surd}"
print_glyph "ū" := "\\ensuremath{\\bar{u}}"

-- HTML math is already in math mode. Keep the same author-facing templates.
print_html_macro "\\ensuremath" := "#1"

namespace MathPresentation

@[print_binder_pattern] def mathematicalBinderPatternPrinter : BinderPatternPrinterCallback := patternText

/-- Opt in a checked equivalence as a coordinate representation. -/
initialize registerBuiltinAttribute {
  name := `tex_coordinates
  descr := "Use this equivalence as a checked coordinate representation in binder patterns"
  add := fun n _ kind => do
    unless kind == .global do throwError "tex_coordinates is a declaration-wide convention"
    let valid ← MetaM.run' <| forallTelescope (← getConstInfo n).type fun _ result => do
      return (← whnf result).getAppFn.isConstOf ``Equiv
    unless valid do throwError "tex_coordinates requires an equivalence"
    modifyEnv fun env => views.addEntry env (`coordinates ++ n, {kind := "coordinates", tex := ""})
}

def coordinateReceiver? (e : Expr) : MetaM (Option Expr) := do
  unless e.getAppFn.isConstOf ``DFunLike.coe || e.getAppFn.isConstOf ``Equiv.toFun do
    return none
  let args := e.getAppArgs
  if args.size < 2 then return none
  let equiv := args[args.size - 2]!
  let .const n _ := equiv.getAppFn | return none
  if (← lookup (`coordinates ++ n)).isNone then return none
  unless (← whnf (← inferType equiv)).getAppFn.isConstOf ``Equiv do return none
  let receiver := args.back!
  if let .fvar id := receiver then
    if equiv.containsFVar id then return none
  return some receiver

@[print_binder_source] def mathematicalBinderPatternSource : BinderPatternSourceCallback := coordinateReceiver?
/-- Membership supplies a bounded binder using its actual operand identity. -/
def membershipBinder? (e : Expr) : MetaM (Option FVarId) := do
  let e := e.consumeMData
  unless e.getAppFn.isConstOf ``Membership.mem do return none
  if (← setBuilderMembership? e).isSome then return none
  let args := e.getAppArgs
  unless args.size == 5 do return none
  let some id := args[4]!.fvarId? | return none
  for arg in args.extract 0 4 do
    if ← dependsOn (← zetaReduce arg) id then return none
  return some id

/-- A canonical set membership can introduce precisely its two tuple members.
The set and its carrier must already be defined before those members. -/
private def pairMembershipBinders? (e : Expr) : MetaM (Option (Array FVarId)) := do
  let some args := cargs? e.consumeMData ``Membership.mem | return none
  unless args.size == 5 do return none
  if (← setBuilderMembership? e).isSome then return none
  let canonical ← mkAppOptM ``Set.instMembership #[some args[0]!]
  unless ← withoutModifyingState (isDefEq args[2]! canonical) do return none
  let some pair := cargs? args[4]!.consumeMData ``Prod.mk | return none
  unless pair.size == 4 do return none
  let some first := pair[2]!.consumeMData.fvarId? | return none
  let some second := pair[3]!.consumeMData.fvarId? | return none
  if first == second then return none
  for id in #[first, second] do
    if (← dependsOn (← zetaReduce args[0]!) id) ||
        (← dependsOn (← zetaReduce args[3]!) id) then return none
  return some #[first, second]

/-- Recognize positivity on the entire domain of a function witness. The
arguments must be precisely the newly quantified data, in order: a bound on
some arguments or a guarded domain is not an unconditional positive codomain.
We retain the exact quantified formula, including strict/non-strict order. -/
private def positiveFunctionBinder? (e : Expr) : MetaM (Option FVarId) := do
  unless e.consumeMData.isForall do return none
  forallTelescope e fun xs body => do
    if xs.isEmpty then return none
    for x in xs do
      if ← isProp (← inferType x) then return none
    let body := body.consumeMData
    let name := body.getAppFn.constName?.getD .anonymous
    unless name == ``LT.lt || name == ``LE.le do return none
    let aa := body.getAppArgs
    unless aa.size == 4 do return none
    let zero := aa[2]!.consumeMData
    unless zero.getAppFn.isConstOf ``OfNat.ofNat &&
        zero.getAppArgs[1]?.any (fun n => n.rawNatLit? == some 0) do return none
    let value := aa[3]!.consumeMData
    let some id := value.getAppFn.fvarId? | return none
    unless value.getAppArgs == xs && !(xs.any fun x => x.fvarId! == id) do return none
    return some id

/-- Display an everywhere positive real-valued function with its positive
codomain. This is only a binding abbreviation: the original universal
condition remains source evidence. Restrict it to nondependent real arguments
and the standard real order and zero; other conditions keep their exact text. -/
private def positiveRealFunctionBinderPresentation? (e : Expr) :
    LatexPrinterM (Option RestrictionPresentation) := do
  if (e.find? fun
      | .mdata md _ => md.getBool `LeanPrint.explicitType false
      | _ => false).isSome then return none
  let some id ← positiveFunctionBinder? e | return none
  if (← hasMatchingNotation e) then return none
  forallTelescope e fun xs body => do
    let some (name, args) := comparisonParts? body | return none
    unless args[0]!.isConstOf ``Real do return none
    let order := if name == ``LT.lt then ``canonicalRealLT else ``canonicalRealLE
    unless ← matchesCanonicalInstance args[1]! (mkConst order) do return none
    unless ← matchesCanonicalInstance args[2]! (mkConst ``canonicalRealZero) do return none
    for x in xs do
      let decl ← x.fvarId!.getDecl
      unless decl.type.isConstOf ``Real && decl.binderInfo.isExplicit do return none
    let real ← textOf (mkConst ``Real)
    let target := real ++ (if name == ``LT.lt then "_{>0}" else "_{\\geq 0}")
    let type := Tex.intercalate " \\to " ((Array.replicate xs.size real).push target)
    return some { binder := id, replacement := some ((← textOf (mkFVar id)) ++ " : " ++ type) }

/-- Regularity introduces only the exact function variable. A condition on an
application or a slice does not describe the whole function's regularity. -/
private def regularityBinderPresentation? (e : Expr) :
    LatexPrinterM (Option RestrictionPresentation) := do
  if e.isMData then return none
  let name := e.getAppFn.constName?.getD .anonymous
  unless [``ContDiff, ``ContDiffOn, ``Continuous, ``ContinuousOn].contains name do return none
  if (← lookup name).isSome || (← hasMatchingNotation e) then return none
  let args := e.getAppArgs
  let onSet := name == ``ContDiffOn || name == ``ContinuousOn
  let some g := args[args.size - (if onSet then 2 else 1)]? | return none
  let some id := g.consumeMData.fvarId? | return none
  let .forallE _ domain target _ ← whnf (← inferType g) | return none
  if target.hasLooseBVars then return none
  let replacement ← if onSet then
      -- The function still has the ambient domain, including points outside S.
      pure ((← renderBinding g) ++ "\\text{ with }" ++ (← textOf e))
    else if name == ``ContDiff then
      let order := args[args.size - 2]!
      pure tex!"{← textOf g}\\in C^\{{← textOf order}}_\{{← textOf args[0]!}}({← textOf domain};{← textOf target})"
    else
      pure tex!"{← textOf g}\\in C({← textOf domain};{← textOf target})"
  return some { binder := id, replacement := some replacement, hasConditions := onSet }

/-- Positive-real notation uses the actual standard order and zero. Authored
type evidence stays in its original comparison rather than being abbreviated. -/
private def positiveRealBinderPresentation? (e : Expr) :
    LatexPrinterM (Option RestrictionPresentation) := do
  if (e.find? fun
      | .mdata md _ => md.getBool `LeanPrint.explicitType false
      | _ => false).isSome then return none
  let some (name, args) := comparisonParts? e | return none
  unless name == ``LT.lt && args[0]!.isConstOf ``Real do return none
  let some id := args[3]!.fvarId? | return none
  if (← lookup (args[2]!.getAppFn.constName?.getD .anonymous)).isSome ||
      (← hasMatchingNotation args[2]!) then return none
  unless ← matchesCanonicalInstance args[1]! (mkConst ``canonicalRealLT) do return none
  unless ← matchesCanonicalInstance args[2]! (mkConst ``canonicalRealZero) do return none
  if (← lookup (e.getAppFn.constName?.getD .anonymous)).isSome ||
      (← hasMatchingNotation e) then return none
  return some { binder := id, replacement := some tex!"{← textOf args[3]!}\\in {← textOf args[0]!}_\{>0}" }

/-- Literal scalar bounds must use both the usual relation and the usual
numeral dictionary. A closed expression or a custom numeral is not a literal. -/
private def scalarLiteralBoundPresentation? (e : Expr) :
    LatexPrinterM (Option RestrictionPresentation) := do
  if let some presentation ← positiveRealBinderPresentation? e then return some presentation
  if (e.find? fun
      | .mdata md _ => md.getBool `LeanPrint.explicitType false
      | _ => false).isSome then return none
  let some (op, args) := comparisonParts? e | return none
  let real := args[0]!.isConstOf ``Real
  let natural := args[0]!.isConstOf ``Nat
  unless real || natural do return none
  if (← lookup (e.getAppFn.constName?.getD .anonymous)).isSome ||
      (← hasMatchingNotation e) then return none
  if (← lookup (args[0]!.constName?.getD .anonymous)).isSome ||
      (← hasMatchingNotation args[0]!) then return none
  let (x, bound, lower) := if args[3]!.isFVar then (args[3]!, args[2]!, true)
    else (args[2]!, args[3]!, false)
  let some id := x.fvarId? | return none
  if bound.hasFVar then return none
  if (← lookup (bound.getAppFn.constName?.getD .anonymous)).isSome ||
      (← hasMatchingNotation bound) then return none
  let order := if real then (if op == ``LT.lt then ``canonicalRealLT else ``canonicalRealLE)
    else if op == ``LT.lt then ``canonicalNatLT else ``canonicalNatLE
  unless ← matchesCanonicalInstance args[1]! (mkConst order) do return none
  unless natural && bound.rawNatLit?.isSome do
    let some numeral := cargs? bound ``OfNat.ofNat | return none
    unless numeral.size == 3 && numeral[0]! == args[0]! && numeral[1]!.rawNatLit?.isSome do return none
    let expected := mkApp (mkConst (if real then ``canonicalRealOfNat else ``canonicalNatOfNat)) numeral[1]!
    unless ← matchesCanonicalInstance numeral[2]! expected do return none
  let value ← textOf bound
  let replacement ← if natural then
      let symbol := if lower then (if op == ``LT.lt then " > " else " \\geq ")
        else if op == ``LT.lt then " < " else " \\leq "
      pure ((← renderBinding x) ++ "\\text{ with }" ++ (← textOf x) ++ symbol ++ value)
    else
      let interval := if lower then
          (if op == ``LT.lt then "(" else "[") ++ value ++ ",\\infty)"
        else "(-\\infty," ++ value ++ (if op == ``LT.lt then ")" else "]")
      pure ((← textOf x) ++ "\\in " ++ interval)
  return some { binder := id, replacement := some replacement, hasConditions := natural }

@[print_restriction] def mathematicalRestrictionBinder : RestrictionBinderCallback := fun e => do
  if let some id ← membershipBinder? e then return some { binder := id }
  if let some ids ← pairMembershipBinders? e then
    return some { binder := ids.back!, binders := ids, replacement := some (← textOf e) }
  if let some presentation ← scalarLiteralBoundPresentation? e then return some presentation
  if let some presentation ← positiveRealFunctionBinderPresentation? e then return some presentation
  if let some id ← positiveFunctionBinder? e then return some { binder := id }
  regularityBinderPresentation? e
end MathPresentation

namespace MathPresentation

/-- Combine adjacent declarations of the same type without changing their scope. -/
def groupedBindings (xs : Array Expr) : LatexPrinterM Tex := do
  let mut result : Array Tex := #[]
  let mut i := 0
  while i < xs.size do
    let first := xs[i]!
    if let some (_, compact, _) ← naturalFamilyData first then
      result := result.push compact
      i := i + 1
      continue
    let ty ← inferType first
    let mut names := #[← textOf first]
    let mut j := i + 1
    while j < xs.size do
      unless (← inferType xs[j]!) == ty do break
      names := names.push (← textOf xs[j]!)
      j := j + 1
    result := result.push ((← bindingPrefix ty) ++ Tex.intercalate ",\\;" names ++
      (← bindingSuffix ty))
    i := j
  return LeanPrint.joinBindingList result

/-- Only genuine order relations can be chained; operands are compared as Lean
expressions, never as printed strings. Each original hypothesis stays exported. -/
def restrictionText (ps : Array Expr) : LatexPrinterM Tex := do
  if ps.size > 1 then
    let mut conjunction := ps.back!
    for p in ps.pop.reverse do conjunction ← mkAppM ``And #[p, conjunction]
    if let some groups ← fanSequence conjunction then
      let items ← groups.mapM fun item => do
        if item.sources.size == 1 then textOf item.sources[0]! else pure item.printed.render.1
      return LeanPrint.joinBindingList items
  let mut rendered : Array Tex := #[]
  let mut i := 0
  while i < ps.size do
    let p := ps[i]!
    if let some (name, aa) := comparisonParts? p then
      let mut j := i + 1
      let mut rhs := aa[3]!
      let mut chain := (← comparisonFormula name aa).render.1
      while j < ps.size do
        let some (nextName, bb) := comparisonParts? ps[j]! | break
        unless rhs == bb[2]! && (← compatibleComparisons (name, aa) (nextName, bb)) do break
        chain := chain ++ comparisonSymbol nextName bb ++ (← textOf bb[3]!)
        rhs := bb[3]!
        j := j + 1
      if j == i + 1 then
        -- Shared lower bounds: m,n ≥ N, not two copies of N ≤ ... .
        let mut upper := #[← textOf aa[3]!]
        while j < ps.size do
          let some (nextName, bb) := comparisonParts? ps[j]! | break
          unless name == nextName && aa[0]! == bb[0]! && aa[1]! == bb[1]! && aa[2]! == bb[2]! do break
          upper := upper.push (← textOf bb[3]!)
          j := j + 1
        if upper.size > 1 then
          chain := LeanPrint.joinBindingList upper ++
            (if aa[0]!.getAppFn.isConstOf ``Set then
              (if name == ``LE.le then " \\supseteq " else " \\supsetneq ")
            else if name == ``LE.le then " \\geq " else " > ") ++ (← textOf aa[2]!)
      rendered := rendered.push chain
      i := j
    else
      rendered := rendered.push (← textOf p)
      i := i + 1
  return LeanPrint.joinBindingList rendered

/-- Align complete telescopes before combining their leaf inequalities. Binder
names may differ; domains, binder kinds, and relation instances must agree. -/
private def quantifiedComparisonChain (ps : Array Expr) :
    LatexPrinterM (Option QuantifiedChainPresentation) := do
  if ps.size < 2 || !ps[0]!.isForall then return none
  forallTelescope ps[0]! fun xs leaf => do
    let some first := comparisonParts? leaf | return none
    -- A proof-dependent comparison is not an ordinary bounded quantifier.
    for i in [:xs.size] do
      if ← isProof xs[i]! then
        if leaf.containsFVar xs[i]!.fvarId! then return none
        for y in xs[i+1:] do
          if (← inferType y).containsFVar xs[i]!.fvarId! then return none
    let mut leaves := #[leaf]
    let mut previous := first
    for p in ps[1:] do
      let mut body := p
      let mut aligned := true
      for x in xs do
        let .forallE _ domain rest info := body.consumeMData | do
          aligned := false
          break
        let declaration ← x.fvarId!.getDecl
        let expectedDomain ← inferType x
        unless info == declaration.binderInfo &&
            (← (withoutModifyingState (isDefEq domain expectedDomain) : MetaM Bool)) do
          aligned := false
          break
        body := rest.instantiate1 x
      unless aligned do break
      let some next := comparisonParts? body | break
      unless previous.2[3]! == next.2[2]! && (← compatibleComparisons previous next) do break
      leaves := leaves.push body
      previous := next
    if leaves.size < 2 then return none
    let mut combined := leaves.back!
    for p in leaves.pop.reverse do combined ← mkAppM ``And #[p, combined]
    let merged ← mkForallFVars xs combined
    let mut data := #[]
    let mut premises := #[]
    for x in xs do
      if ← isProof x then premises := premises.push (← inferType x)
      else data := data.push x
    let mut binderText ← groupedBindings data
    if !data.isEmpty && !premises.isEmpty then
      if let some aa := cargs? premises[0]! ``Membership.mem then
        if aa.size == 5 && aa[4]! == data.back! && (← setBuilderMembership? premises[0]!).isNone then
          let canonical ← mkAppOptM ``Set.instMembership #[some aa[0]!]
          if ← (withoutModifyingState (isDefEq aa[2]! canonical) : MetaM Bool) then
            let initial ← groupedBindings data.pop
            binderText := (if initial.plain.isEmpty then ("" : Tex) else initial ++ ";\\;") ++ (← textOf premises[0]!)
            premises := premises.extract 1 premises.size
    let guards ← if premises.isEmpty then pure ("" : Tex) else
      pure ("\\text{ with }" ++ (← restrictionText premises))
    return some {
      count := leaves.size
      merged := merged
      printed := atomTex ("\\forall " ++ binderText ++ guards ++ ",\\;" ++ (← restrictionText leaves))
    }

@[print_quantified_chain] def mathematicalQuantifiedChainPresentation : QuantifiedChainPresentationCallback := quantifiedComparisonChain

private def nonnegativeFunction? (p : Expr) : Option (Expr × Expr) := do
  let .forallE _ domain body _ := p.consumeMData | none
  let some (name, aa) := comparisonParts? body | none
  guard (name == ``LE.le)
  let zero := aa[2]!.consumeMData
  guard (zero.getAppFn.isConstOf ``OfNat.ofNat && zero.getAppArgs[1]!.rawNatLit? == some 0)
  let rhs := aa[3]!.consumeMData
  let .app f (.bvar 0) := rhs | none
  guard (!f.hasLooseBVars)
  return (f, domain)

private def isBinderRestriction (p : Expr) (xs : Array Expr) : Bool :=
  let p := p.consumeMData
  let n := p.getAppFn.constName?.getD .anonymous
  ([``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne, ``Membership.mem, ``IsCompact, ``Set.Subset, ``Even, ``Finset.Nonempty,
      ``MeasureTheory.IsProbabilityMeasure, ``MeasureTheory.IsFiniteMeasure].contains n || (nonnegativeFunction? p).isSome) &&
    xs.any (fun x => p.containsFVar x.fvarId!)

/-- Group repeated membership/property introductions by typed identity.
Every consumed assumption remains in the export's source binding inventory. -/
private def sharedPropertyGroup (bound : Array (Expr × Bool)) (start : Nat) :
    LatexPrinterM (Option BinderGroupPresentation) := do
  let mut cursor := start
  let mut objects : Array Expr := #[]
  while cursor < bound.size do
    let x := bound[cursor]!.1
    if ← isProp (← inferType x) then break
    if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then break
    objects := objects.push x
    cursor := cursor + 1
  if objects.isEmpty then return none
  let mut container? : Option Expr := none
  let mut predicate? : Option Expr := none
  let mut names : Array Tex := #[]
  let mut objectIndex := 0
  while objectIndex < objects.size do
    let x := objects[objectIndex]!
    if cursor + 1 >= bound.size then return none
    let (membership, membershipUsed) := bound[cursor]!
    let (property, propertyUsed) := bound[cursor + 1]!
    if membershipUsed || propertyUsed then return none
    let some args := cargs? (← inferType membership) ``Membership.mem | return none
    unless args.size == 5 && args[4]! == x do return none
    unless (← inferType args[3]!).getAppFn.isConstOf ``Set do return none
    unless ← LeanTeX.dictionaryMatchesNotationContext args[2]! do return none
    let container := args[3]!
    let propertyType ← instantiateMVars (← inferType property)
    unless ← isProp propertyType do return none
    -- Do not hide a set-dependent property or a reference to another object.
    if (propertyType.find? (· == container)).isSome then return none
    let predicate ← mkLambdaFVars #[x] propertyType
    if let some previous := container? then
      unless previous == container do return none
    else container? := some container
    if let some previous := predicate? then
      unless ← (withoutModifyingState (isDefEq previous predicate) : MetaM Bool) do return none
    else predicate? := some predicate
    names := names.push (← textOf x)
    cursor := cursor + 2
    objectIndex := objectIndex + 1
    -- Also accept the common telescope x,hx,hPx,y,hy,hPy.
    if objectIndex == objects.size && cursor < bound.size then
      let y := bound[cursor]!.1
      unless ← isProp (← inferType y) do
        unless (← inferType y) == (← inferType objects[0]!) do break
        objects := objects.push y
        cursor := cursor + 1
  if objects.size < 2 then return none
  let some container := container? | return none
  let some predicate := predicate? | return none
  let predicate := match predicate with
    | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVars then f else predicate
    | _ => predicate
  return some {
    start := start
    count := cursor - start
    tex := Tex.intercalate ",\\;" names ++ "\\in " ++ (← textOf container) ++
      "\\text{, each satisfying }" ++ (← textOf predicate) }

/-- Read a whole variable block and its adjacent, proof-independent restrictions.
Do not cross a let, an existential, or a proof used by subsequent terms. -/
def boundedGroups (bound : Array (Expr × Bool)) : LatexPrinterM (Array BinderGroupPresentation) := do
  let mut groups := #[]
  let mut i := 0
  while i < bound.size do
    if let some group ← sharedPropertyGroup bound i then
      groups := groups.push group
      i := i + group.count
      continue
    if ← isProp (← inferType bound[i]!.1) then
      let mut propositions := #[]
      for (x, dependent) in bound[i:] do
        let p ← inferType x
        unless !dependent && (← isProp p) do break
        propositions := propositions.push p
      if let some chain ← quantifiedComparisonChain propositions then
        groups := groups.push {start := i, count := chain.count, tex := chain.printed.render.1}
        i := i + chain.count
      else
        i := i + 1
      continue
    let start := i
    let mut xs := #[]
    while i < bound.size do
      if ← isProp (← inferType bound[i]!.1) then break
      if i > start && (← sharedPropertyGroup bound i).isSome then break
      xs := xs.push bound[i]!.1
      i := i + 1
    let mut ps := #[]
    while i < bound.size do
      let (x, dependent) := bound[i]!
      let p ← inferType x
      unless !dependent && isBinderRestriction p xs do break
      ps := ps.push p
      i := i + 1
    unless ps.isEmpty do
      let restrictions ← ps.mapM scalarLiteralBoundPresentation?
      let mut consumed : Array Nat := #[]
      let mut scalarBindings : Array Tex := #[]
      if restrictions.all Option.isSome then
        for x in xs do
          let matching := (List.range restrictions.size).filter fun j =>
            restrictions[j]!.any (fun restriction => restriction.binder == x.fvarId!)
          if let [j] := matching then
            if let some replacement := restrictions[j]!.bind (·.replacement) then
              scalarBindings := scalarBindings.push replacement
              consumed := consumed.push j
            else scalarBindings := scalarBindings.push (← renderBinding x)
          else scalarBindings := scalarBindings.push (← renderBinding x)
      unless consumed.isEmpty do
        let mut remaining := #[]
        for j in [:ps.size] do
          unless consumed.contains j do remaining := remaining.push ps[j]!
        let suffix ← if remaining.isEmpty then pure ("" : Tex)
          else pure ("\\text{ with }" ++ (← restrictionText remaining))
        groups := groups.push {start, count := i - start, tex := LeanPrint.joinBindingList scalarBindings ++ suffix}
        continue
      let mut binderText ← groupedBindings xs
      let mut membershipDomain := false
      -- A membership of exactly the introduced variable/pair already supplies
      -- the ambient space. More complicated expressions retain explicit types.
      if let some aa := cargs? ps[0]! ``Membership.mem then
        let receiver := aa.back!.consumeMData
        let pair ← pairMembershipBinders? ps[0]!
        let predicate ← setBuilderMembership? ps[0]!
        let covers := if xs.size == 1 then receiver == xs[0]! else if predicate.isSome then
          match cargs? receiver ``Prod.mk with
          | some parts => parts.size == 4 && xs.size == 2 && parts[2]! == xs[0]! && parts[3]! == xs[1]!
          | none => false
        else pair.any (fun ids => ids == xs.map (·.fvarId!))
        if covers then
          if predicate.isSome then
            -- The displayed predicate no longer introduces its variables.
            -- Retain the original receiver and its actual ambient type.
            binderText := (← textOf receiver) ++ "\\in " ++ (← textOf (← inferType receiver))
          else
            binderText ← textOf ps[0]!
            ps := ps.extract 1 ps.size
            membershipDomain := true
      if xs.size == 1 && !ps.isEmpty && ps[0]!.getAppFn.isConstOf ``IsCompact &&
          ps[0]!.getAppArgs.back?.any (fun s => s.consumeMData == xs[0]!) then
        binderText := "\\text{compact }" ++ binderText
        ps := ps.extract 1 ps.size
        -- Compactness qualifies this set, never an image or a containing set.
        if !membershipDomain && !ps.isEmpty &&
            (((cargs? ps[0]! ``Set.Subset).any fun aa =>
              aa.size == 3 && aa[1]!.consumeMData == xs[0]!) ||
            ((comparisonParts? ps[0]!).any fun (_, aa) =>
              aa[0]!.getAppFn.isConstOf ``Set && aa[2]!.consumeMData == xs[0]!)) then
          binderText := "\\text{compact }" ++ (← textOf ps[0]!)
          ps := ps.extract 1 ps.size
      -- Unary mathematical classes qualify the introduced object as nouns.
      -- Their proof binders were already checked for dependency above.
      let mut descriptor : Tex := ""
      if xs.size == 1 then
        let x := xs[0]!
        let mut remaining := #[]
        for p in ps do
          let p := p.consumeMData
          let name := p.getAppFn.constName?.getD .anonymous
          let applies := p.getAppArgs.back? == some x
          if applies && name == ``Even then
            descriptor := descriptor ++ "\\text{even }"
          else if applies && name == ``Finset.Nonempty then
            descriptor := descriptor ++ "\\text{nonempty }"
          else if applies && (name == ``MeasureTheory.IsProbabilityMeasure ||
              name == ``MeasureTheory.IsFiniteMeasure) then
            if let some measureArgs := cargs? (← inferType x) ``MeasureTheory.Measure then
              descriptor := descriptor ++ (if name == ``MeasureTheory.IsProbabilityMeasure then
                "\\text{probability measure }" else "\\text{finite measure }")
              binderText := (← textOf x) ++ "\\text{ on }" ++ (← textOf measureArgs[0]!)
            else remaining := remaining.push p
          else remaining := remaining.push p
        ps := remaining
      -- Introduce the domain before its bound: “n ∈ ℕ with n ≥ N”.
      -- Keep the ambient type and consume only the corresponding proof binder.
      if xs.size == 1 && ps.size == 1 && !membershipDomain then
        if let some (op, aa) := comparisonParts? ps[0]! then
          let x := xs[0]!
          if !aa[0]!.getAppFn.isConstOf ``Set && (aa[2]! == x || aa[3]! == x) then
            let bound ← if aa[2]! == x then pure (← comparisonFormula op aa).render.1 else
              pure ((← textOf x) ++ (if op == ``LE.le then " \\geq " else " > ") ++ (← textOf aa[2]!))
            binderText := (← printBinding x) ++ "\\text{ with }" ++ bound
            ps := #[]
      let suffix ← if ps.isEmpty then pure ("" : Tex) else
        if ps.size == 1 then
          match nonnegativeFunction? ps[0]! with
          | some (f, domain) => pure ("\\text{ with }" ++ (← textOf f) ++
              "\\geq0\\text{ on }" ++ (← textOf domain))
          | none => pure ("\\text{ with }" ++ (← restrictionText ps))
        else pure ("\\text{ with }" ++ (← restrictionText ps))
      groups := groups.push {start, count := i - start, tex := descriptor ++ binderText ++ suffix}
  return groups

@[print_binder_group] def mathematicalBinderGroupPresentation : BinderGroupPresentationCallback := boundedGroups
end MathPresentation


/- Authored type ascriptions and coercions carry `LeanPrint.explicitType`.
   Let the shared LeanTeX metadata rule display them, including scalar and
   conversion cases; inferred elaborator coercions have no marker. -/


namespace MathPresentation
/-- Smooth and analytic orders are different in WithTop ENat. -/
latex_pp_app_rules (const := Top.top)
  | _, #[ty, _] => do
    if ← isDefEq ty (mkConst ``ENat) then return atom "\\infty"
    if ← isDefEq ty (mkApp (mkConst ``WithTop [Level.zero]) (mkConst ``ENat)) then
      return atom "\\omega"
    failure
end MathPresentation


namespace MathPresentation
/-- A function on a finite ordinal is an indexed family, not a typed lambda. -/
latex_pp_rules (kind := lam)
  | .lam n domain body bi => do
    guard ((cargs? domain ``Fin).isSome)
    let n ← getUnusedName n body
    withLocalDecl n bi domain fun x => do
      let value := body.instantiate1 x
      guard (!(← inferType value).isSort)
      return atomTex tex!"\\left({← textOf value}\\right)_\{{← textOf x}\\in {← textOf domain}}"
end MathPresentation

namespace MathPresentation
/-- Constructor coordinates compute before printing; subtype coercions retain
exactly the underlying mathematical object. No arbitrary record field is hidden. -/
latex_pp_rules (kind := proj)
  | .proj n i value => do
    if n == ``Subtype && i == 0 then return ← latexPP value
    guard (n == ``Prod && i < 2)
    if let some entries := cargs? value.consumeMData ``Prod.mk then
      if entries.size == 4 then return ← latexPP entries[i + 2]!
    return atomTex tex!"\\pi_{i + 1}({← textOf value})"
end MathPresentation

namespace MathPresentation
/-- The collaborator's explicit convention identifies an option with its value
in prose, while the exported Lean equality retains its Option type. -/
private def optionEquality (a b : Expr) : LatexPrinterM (Option Tex) := do
  if let some #[_, value] := cargs? b ``Option.some then
    return some ((← textOf a) ++ "\\text{ is well defined and }" ++ (← textOf a) ++ " = " ++ (← textOf value))
  if b.getAppFn.isConstOf ``Option.none then
    return some ((← textOf a) ++ "\\text{ is ill-defined}")
  return none

latex_pp_app_rules (const := Eq)
  | _, #[type, a, b] => do
    if let some #[_] := cargs? type ``Option then
      if let some shown ← optionEquality a b then return rowTex shown
      if let some shown ← optionEquality b a then return rowTex shown
    if (type.isProp && b.isConstOf ``False) || (type.isConstOf ``Bool && b.isConstOf ``Bool.false) then
      return rowTex ((← textOf a) ++ "\\text{ fails}")
    if (type.isProp && a.isConstOf ``False) || (type.isConstOf ``Bool && a.isConstOf ``Bool.false) then
      return rowTex ((← textOf b) ++ "\\text{ fails}")
    failure

latex_pp_app_rules (const := Ne)
  | _, #[type, a, b] => do
    if (type.isProp && b.isConstOf ``False) || (type.isConstOf ``Bool && b.isConstOf ``Bool.false) then
      return rowTex ((← textOf a) ++ "\\text{ holds}")
    if (type.isProp && a.isConstOf ``False) || (type.isConstOf ``Bool && a.isConstOf ``Bool.false) then
      return rowTex ((← textOf b) ++ "\\text{ holds}")
    failure
end MathPresentation

namespace MathPresentation
latex_pp_app_rules (const := Option)
  | _, #[type] => return applied (atom "\\operatorname{Option}") (← latexPP type)
latex_pp_app_rules (const := Option.some)
  | _, #[_, value] => return applied (atom "\\operatorname{some}") (← latexPP value)
latex_pp_app_rules (const := Option.none)
  | _, #[_] => return atom "\\operatorname{none}"
end MathPresentation
