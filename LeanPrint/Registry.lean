import LeanTeX.RuleSyntax
import LeanTeX.LatexChar
import Lean.DeclarationRange
import LeanPrint.Hooks
import LeanPrint.Core.Model

/-! Document-local presentation registry. This module imports Lean and LeanTeX machinery only.
Templates must use every explicit visible argument. Structure fields always
retain their receiver, so different record values remain distinguishable. -/
open Lean Meta Elab Command LeanTeX
namespace LeanPrint

/-- Declaration-local names for inherited projections; keyed by expression identity. -/
initialize inheritedNames : EnvExtension (ExprMap String) ←
  registerEnvExtension (pure {})

/-- Local binder-pattern typography retains the printer tree for the current
elaboration context. `views` keeps only the portable static spelling. -/
initialize localPresentation : EnvExtension (NameMap Tex) ←
  registerEnvExtension (pure {})

def lookupLocalPresentation (n : Name) : CoreM (Option Tex) := do
  return (localPresentation.getState (← getEnv)).find? n

structure View where
  kind : String
  tex : String
  parameterNames : Array (Nat × String) := #[]
  arity : Nat := 0
  /-- Telescope positions chosen by the annotation, including explicitly
  requested implicit data. Absent for older rules using visible arguments. -/
  templateArguments : Option (Array Nat) := none
  precedence : Nat := 1024
  deriving Inhabited, Repr

/-- Authoritative declaration-attribute snapshot. An empty map records absence;
later annotation commands cannot retroactively style an earlier selection. -/
structure AttributeSnapshot where
  names : NameMap View := {}
  notations : NameMap View := {}
  deriving Inhabited

initialize capturedAttributes : EnvExtension (Option AttributeSnapshot) ←
  registerEnvExtension (pure none)

initialize views : SimplePersistentEnvExtension (Name × View) (NameMap View) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.views
    addEntryFn := fun s (n, v) => s.insert n v
    addImportedFn := fun arrays => Id.run do
      let mut s := {}
      for entries in arrays do
        for (n, v) in entries do s := s.insert n v
      return s
  }

def atom := LatexData.atomText
def row := LatexData.ofText
def atomTex := LatexData.atomText
def rowTex := LatexData.ofText
def textOf (e : Expr) : LatexPrinterM Tex := return (← latexPP e).render.1

/-- Symbolic operands in notation previews use the presentation's name renderer.
The default is a literal identifier, with TeX's reserved characters escaped. -/
def defaultNamePrinter (n : Name) : String :=
  n.simpMacroScopes.toString.foldl (fun s c => s ++
    (if "\\{}_$%&#".contains c then "\\" ++ String.singleton c else String.singleton c)) ""

abbrev NamePrinterCallback := Name → String
unsafe def initNamePrinter : IO (Hook NamePrinterCallback) :=
  Hook.init { name := `print_name, valueTypeName := ``NamePrinterCallback }
@[init initNamePrinter] opaque namePrinter : Hook NamePrinterCallback

def previewName (n : Name) : CoreM String := do
  return ((← namePrinter.get).getD defaultNamePrinter) n

def explicitArgs (as : Array Expr) (ks : Array ParamKind) : MetaM (Array Expr) := do
  profilePrinterM "LeanPrint.explicitArgs" (← getOptions) do
    let mut out := #[]
    for a in as, k in ks do
      if k.bInfo.isExplicit && !k.bInfo.isInstImplicit && !(← isProof a) then out := out.push a
    return out

def cargs? (e : Expr) (n : Name) : Option (Array Expr) :=
  if e.getAppFn.isConstOf n then some e.getAppArgs else none

def lastArg? (e : Expr) (n : Name) : Option Expr := (cargs? e n).bind (·.back?)

def addView (n : Name) (v : View) : CommandElabM Unit := do
  if (views.getState (← getEnv)).contains n then throwError "Duplicate notation for {n}"
  modifyEnv fun env => views.addEntry env (n, v)

/-- Metadata attached to the declaration that it describes. No external alias table. -/
declare_syntax_cat texParameterName
syntax ident " := " str : texParameterName
syntax (name := tex_name) "tex_name " str (&"names" " := " "(" texParameterName,* ")")? : attr
syntax (name := tex_notation) "tex_notation " str (" (" &"prec" " := " num ")")? : attr

/-- Local presentation of an existing declaration uses Lean's ordinary attribute
scope. No new term, alias or notation is introduced. -/
initialize presentationOverrides : SimpleScopedEnvExtension (Name × View) (NameMap View) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun state (name, view) => state.insert name view
  }

/-- Keep declaration-owned metadata persistent, while allowing ordinary
`attribute [local ...]` / `attribute [scoped ...]` on imported declarations. -/
def registerPresentationAttribute (toView : α → View)
    (impl : ParametricAttributeImpl α) : IO (ParametricAttribute α) := do
  let ext ← registerParametricAttributeExt (α := α) impl.ref impl.preserveOrder impl.filterExport
  let attr : AttributeImpl := {
    impl.toAttributeImplCore with
    add := fun decl stx kind => do
      let value ← impl.getParam decl stx
      if kind == .global then
        unless ((← getEnv).getModuleIdxFor? decl).isNone do
          throwAttrDeclInImportedModule impl.name decl
        modifyEnv fun env => ext.addEntry (asyncDecl := decl) env (decl, value)
        impl.afterSet decl value
      else
        presentationOverrides.add (decl, toView value) kind
  }
  registerBuiltinAttribute attr
  return {attr, ext, preserveOrder := impl.preserveOrder}

initialize texName : ParametricAttribute View ← registerPresentationAttribute id {
  name := `tex_name
  descr := "The TeX name of a declaration, optionally with declaration-local parameter names"
  getParam := fun decl stx => do
    let `(attr| tex_name $value:str $[names := ($aliases:texParameterName,*)]?) := stx
      | throwError "Expected tex_name followed by a string and optional names := (...)"
    let parameters ← MetaM.run' <| forallTelescope (← getConstInfo decl).type fun xs _ =>
      xs.mapM fun x => return (← x.fvarId!.getDecl).userName.simpMacroScopes
    let mut names := #[]
    for alias in aliases.map (·.getElems) |>.getD #[] do
      let `(texParameterName| $name:ident := $tex:str) := alias | throwError "Expected parameter := TeX string"
      let candidates := parameters.toList.zipIdx.filter fun (n, _) => n == name.getId
      let [( _, index)] := candidates
        | throwErrorAt name "Expected one parameter named '{name.getId}' in {decl}; found {candidates.length}"
      if names.any (fun (i, _) => i == index) then throwErrorAt name "Duplicate TeX name for parameter '{name.getId}'"
      if tex.getString.trimAscii.toString.isEmpty then throwErrorAt tex "A parameter's TeX name cannot be empty"
      names := names.push (index, tex.getString)
    return {kind := "symbol", tex := value.getString, parameterNames := names}
}

/-- A bound component of a record schema may have a mathematical name of its
own. This is distinct from a projection template, which requires a receiver. -/
syntax (name := tex_field_name) "tex_field_name " str : attr

initialize schemaFieldNames : SimpleScopedEnvExtension (Name × String) (NameMap String) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun state (name, tex) => state.insert name tex
  }

initialize registerBuiltinAttribute {
  name := `tex_field_name
  descr := "The TeX name of a bound component in a record schema (not its projection)"
  add := fun decl stx kind => do
    let `(attr| tex_field_name $value:str) := stx
      | throwError "Expected tex_field_name followed by a TeX string"
    unless ((← getEnv).getProjectionFnInfo? decl).isSome do
      throwError "tex_field_name applies only to structure projections"
    if kind == .global then
      unless ((← getEnv).getModuleIdxFor? decl).isNone do
        throwAttrDeclInImportedModule `tex_field_name decl
    let tex := value.getString
    if tex.trimAscii.toString.isEmpty || tex.contains '@' then
      throwError "A schema field name must be nonempty and cannot contain template slots"
    schemaFieldNames.add (decl, tex) kind
}

def declarationParameterNames (n : Name) : CoreM (Array (Nat × String)) := do
  let env ← getEnv
  if let some v := (presentationOverrides.getState env).find? n then
    if !v.parameterNames.isEmpty then return v.parameterNames
  let view := match capturedAttributes.getState env with
    | some snapshot => snapshot.names.find? n
    | none => texName.getParam? env n
  return view.map (·.parameterNames) |>.getD #[]

/-- Resolve names to this telescope's free-variable identities. Nested binders
with the same source spelling do not inherit a declaration parameter's name. -/
def withParameterNames (n : Name) (xs : Array Expr) (k : LatexPrinterM α) : LatexPrinterM α := do
  let mut env ← getEnv
  for (index, tex) in ← declarationParameterNames n do
    if let some x := xs[index]? then
      env := views.addEntry env (`localName ++ x.fvarId!.name, {kind := "symbol", tex})
  withEnv env k

initialize texNotation : ParametricAttribute View ← registerPresentationAttribute id {
  name := `tex_notation
  descr := "Notation using every explicit non-proof parameter, with additional requested source parameters"
  getParam := fun decl stx => do
    let `(attr| tex_notation $value:str $[(prec := $prec:num)]?) := stx
      | throwError "Expected tex_notation followed by a template"
    let selected ← MetaM.run' <| forallTelescope (← getConstInfo decl).type fun xs _ => do
      let mut names := #[]
      for x in xs, index in [:xs.size] do
        let d ← x.fvarId!.getDecl
        let name := d.userName.simpMacroScopes.toString
        let requested := (value.getString.splitOn ("@" ++ name ++ "@")).length > 1
        if requested || (d.binderInfo.isExplicit && !d.binderInfo.isInstImplicit && !(← isProp d.type)) then
          if names.any (fun (_, previous) => previous == name) then
            throwError "Ambiguous parameter name '{name}' in notation for {decl}"
          names := names.push (index, name)
      return names
    let names := selected.map (·.2)
    let mut tex := value.getString
    for i in [:names.size] do
      let token := "@" ++ names[i]! ++ "@"
      unless (tex.splitOn token).length > 1 do
        throwError "Notation for {decl} drops parameter '{names[i]!}'"
      tex := tex.replace token ("#LEANPRINT" ++ toString i ++ "#")
    if tex.contains '@' then throwError "Unknown parameter in notation for {decl}"
    for i in [:names.size] do
      tex := tex.replace ("#LEANPRINT" ++ toString i ++ "#") s!"@{i}@"
    return {
      kind := "template"
      tex := tex
      arity := names.size
      templateArguments := some (selected.map (·.1))
      precedence := prec.map (·.getNat) |>.getD 1024
    }
}

def lookup (n : Name) : CoreM (Option View) := do
  let env ← getEnv
  if let some v := (presentationOverrides.getState env).find? n then return some v
  match capturedAttributes.getState env with
  | some snapshot =>
    if let some v := snapshot.notations.find? n then return some v
    if let some v := snapshot.names.find? n then return some v
  | none =>
    if let some v := texNotation.getParam? env n then return some v
    if let some v := texName.getParam? env n then return some v
  return (views.getState env).find? n

/-- Substitute a declaration template one occurrence at a time. A complete script
slot supplies its own grouping and renders compactly; unprotected slots retain
precedence parentheses. Repeated operands may occur in different contexts. -/
partial def renderDeclarationTemplate (template : String) (args : Array Expr) :
    LatexPrinterM Tex := do
  let (rendered, used) ← go (template.splitOn "@")
  for i in [:args.size] do
    guard (used.contains i)
  return rendered
where
  go : List String → LatexPrinterM (Tex × Array Nat)
    | before :: index :: after :: rest => do
      let some i := index.toNat? | failure
      let some arg := args[i]? | failure
      let script := (before.endsWith "_{" || before.endsWith "^{") && after.startsWith "}"
      let enclosed := script ||
        (before.endsWith "(" && after.startsWith ")") ||
        (before.endsWith "[" && after.startsWith "]") ||
        (before.endsWith "\\sqrt{" && after.startsWith "}")
      let rendered ← withExtraSmallness (if script then 2 else 0) do
        if ← isProof arg then
          latexPPFor arg `selectedProofOperand <|> latexPP arg
        else latexPP arg
      let (suffix, used) ← go (after :: rest)
      return (before ++ (if enclosed then rendered.render.1 else rendered.toAtom.render.1) ++
        suffix, used.push i)
    | [last] => pure (last, #[])
    | [] => pure ("", #[])
    | _ => failure

/-- Apply a captured declaration-owned template. Core hosts and optional
mathematical profiles share exactly the same operand and precedence checks. -/
def renderTemplateApplication (v : View) (f : Expr) (raw : Array Expr)
    (ks : Array ParamKind) : LatexPrinterM LatexData := do
  guard (v.kind == "template")
  guard (ks.size ≥ raw.size)
  let visible ← explicitArgs raw ks
  if let some positions := v.templateArguments then
    if positions.any (· ≥ raw.size) then
      return ← latexPP (← etaExpand (mkAppN f raw))
    -- Metadata identifies distinct formal source slots. Repeated textual use
    -- of one slot belongs in the template, never a duplicated position vector
    -- that could mask a missing explicit data operand.
    for i in [:positions.size] do
      guard (!(positions.extract 0 i).contains positions[i]!)
    for i in [:raw.size] do
      if ks[i]!.bInfo.isExplicit && !(← isProof raw[i]!) then
        guard (positions.contains i)

  let args := v.templateArguments.map (fun positions => positions.map (raw[·]!)) |>.getD visible
  if args.size < v.arity then return ← latexPP (← etaExpand (mkAppN f raw))
  guard (args.size == v.arity)
  let tex ← renderDeclarationTemplate v.tex args
  if v.precedence == 1024 then return atomTex tex
  return (rowTex tex).resetBP (.NonAssoc v.precedence) (.NonAssoc v.precedence)

end LeanPrint

register_option LeanPrint.exposeLocalDeclarations : Bool := {
  defValue := false
  descr := "Use symbolic names for source declarations in the current Lean module"
}

namespace LeanPrint

/-- The editor exposes the current file, while reference documents expose their
selected entries. Query only names actually printed; constructing a registry of
every local constant for every declaration is quadratic on large documents. -/
def isExposed (n : Name) : CoreM Bool := do
  if (← lookup (`exposed ++ n)).isSome then return true
  unless exposeLocalDeclarations.get (← getOptions) do return false
  let some ci := (← getEnv).constants.map₂.find? n | return false
  unless ci matches .defnInfo _ | .thmInfo _ | .inductInfo _ do return false
  return (← findDeclarationRanges? n).isSome

/-- Independent proof fields of a proposition record are equivalent to their
conjunction. Dependent fields need existential binders, not erased witnesses. -/
private def propositionStructureExpansion? (e : Expr) : MetaM (Option Expr) := do
  let .const name levels := e.getAppFn | return none
  let some _ := getStructureInfo? (← getEnv) name | return none
  unless ← isProp e do return none
  let info ← getConstInfoInduct name
  let ctor ← getConstInfoCtor info.ctors.head!
  let args := e.getAppArgs
  unless args.size == ctor.numParams do return none
  let type ← inferType (mkAppN (.const ctor.name levels) args)
  forallTelescope type fun fields _ => do
    let mut conditions := #[]
    for field in fields do
      let condition ← inferType field
      unless ← isProp condition do
        throwError "tex_expand requires proposition-valued structure fields"
      if fields.any (fun other => condition.containsFVar other.fvarId!) then
        throwError "tex_expand requires independent structure fields"
      conditions := conditions.push condition
    let some last := conditions.back? | return some (mkConst ``True)
    return some <| conditions.pop.foldr (mkApp2 (mkConst ``And)) last

/-- Opt-in expansion uses the actual Lean definition or proposition fields,
not a second display formula.
The marker has its own key, so the declaration can still have a displayed name. -/
syntax (name := tex_expand) "tex_expand" : attr

initialize registerBuiltinAttribute {
  name := `tex_expand
  descr := "Render applications using the definition or independent proposition fields"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    unless info matches .defnInfo _ do
      unless (getStructureInfo? (← getEnv) decl).isSome do
        throwError "tex_expand requires a definition or proposition structure"
      MetaM.run' <| forallTelescope info.type fun params result => do
        unless result.isProp do
          throwError "tex_expand requires a proposition structure"
        let some _ ← propositionStructureExpansion?
            (mkAppN (mkConst decl (info.levelParams.map Level.param)) params)
          | throwError "tex_expand requires a fully applied proposition structure"
        pure ()
    let entry := (`expand ++ decl, {kind := "expand", tex := "" : View})
    if kind == .global then
      modifyEnv fun env => views.addEntry env entry
    else
      presentationOverrides.add entry kind
}

register_option suppressExpansion : Name := {
  defValue := .anonymous
  descr := "Keep a declaration's own signature symbolic when displaying its body"
}

def presentationExpansion? (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  if suppressExpansion.get (← getOptions) == n then return none
  if (← lookup (`expand ++ n)).isNone then return none
  if (getStructureInfo? (← getEnv) n).isSome then
    return ← propositionStructureExpansion? e
  let some value ← unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (← Core.betaReduce value)

/-- Authored declaration templates precede application-specific mathematical
rules. More-specific expression rules retain native notation precedence. -/
def declarationApplication : LatexPrinter := fun e => do
  guard e.isApp
  if let some expanded ← presentationExpansion? e then return ← latexPP expanded
  let f := e.getAppFn
  let .const name _ := f | failure
  let some view ← lookup name | failure
  renderTemplateApplication view f e.getAppArgs (← getParamKinds e)

/-- Unnamed type abbreviations are implementation aliases, not new mathematical
spaces. Preserve explicitly supplied notation and a definition's own signature. -/
def unnamedTypeAbbreviation? (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  if suppressExpansion.get (← getOptions) == n || (← lookup n).isSome then return none
  let .defnInfo info ← getConstInfo n | return none
  unless info.hints matches .abbrev do return none
  unless ← isType e do return none
  let some value ← unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (← Core.betaReduce value)

@[latex_pp_app any] def expandedApplication : LatexAppPrinter := fun f args _ => do
  let some expanded ← presentationExpansion? (mkAppN f args) | failure
  latexPP expanded

/-- Recognize single-constructor record elimination using Lean's matcher metadata.
Multi-branch matches and arbitrary recursors are not disguised as local definitions. -/
inductive BinderPattern where
  | leaf (index : Nat)
  | node (constructorType : Name) (children : Array BinderPattern)
  deriving Inhabited

/-- Recover nested constructor grouping and projections from Lean's pattern
metadata, retaining the original alternative's parameter order. -/
partial def patternProjectionData (pattern : Meta.Match.Pattern) (receiver : Expr)
    (path : Name) (vars : Array LocalDecl) :
    MetaM (Option (BinderPattern × Array (Nat × Expr × Name))) := do
  match pattern with
  | .var id =>
    let some i := vars.findIdx? (fun d => d.fvarId == id) | return none
    return some (.leaf i, #[(i, receiver, path)])
  | .ctor ctor _ _ children =>
    let info ← getConstInfoCtor ctor
    let some si := getStructureInfo? (← getEnv) info.induct | return none
    unless children.length == si.fieldNames.size do return none
    let mut shapes := #[]
    let mut values := #[]
    for child in children, field in si.fieldNames do
      let projected ← mkProjection receiver field
      let some (shape, entries) ← patternProjectionData child projected (path ++ field) vars
        | return none
      shapes := shapes.push shape
      values := values ++ entries
    return some (.node info.induct shapes, values)
  | _ => return none

structure RecordMatch where
  value : Expr
  structureName : Name
  fields : Array Name
  alternative : Expr
  projections : Array Expr := #[]
  shape : BinderPattern := default

def recordMatch? (e : Expr) : MetaM (Option RecordMatch) := do
  profilePrinterM "LeanPrint.recordMatch" (← getOptions) do
    let some m ← matchMatcherApp? e (alsoCasesOn := true) | return none
    if !(m.discrs.size == 1 && m.alts.size == 1 && m.remaining.isEmpty) then return none
    let ty ← whnf (← inferType m.discrs[0]!)
    let .const typeName _ := ty.getAppFn | return none
    let some si := getStructureInfo? (← getEnv) typeName | return none
    if (← getMatcherInfo? m.matcherName).isSome then
      let input ← Meta.Match.getMkMatcherInputInContext m false
      let [lhs] := input.lhss | return none
      let [pattern] := lhs.patterns | return none
      let vars := lhs.fvarDecls.toArray
      unless vars.size == m.altNumParams[0]! do return none
      let some (shape, entries) ← patternProjectionData pattern m.discrs[0]! .anonymous vars
        | return none
      let entries := entries.qsort (fun a b => a.1 < b.1)
      unless entries.size == vars.size do return none
      return some {
        value := m.discrs[0]!
        structureName := si.structName
        fields := entries.map (·.2.2)
        projections := entries.map (·.2.1)
        alternative := m.alts[0]!
        shape := shape }
    unless m.altNumParams[0]! == si.fieldNames.size do return none
    return some {
      value := m.discrs[0]!
      structureName := si.structName
      fields := si.fieldNames
      alternative := m.alts[0]!
      shape := .node si.structName (si.fieldNames.mapIdx fun i _ => .leaf i)
    }

/-- Open the actual alternative with local definitions equal to the record projections.
The callback sees source names and dependent types in their correct scope. -/
partial def withRecordFields (m : RecordMatch)
    (k : Array (Expr × Expr × Name) → Expr → LatexPrinterM α)
    (freshNames : Bool := true) : LatexPrinterM α :=
  go 0 m.alternative #[]
where
  go (i : Nat) (alt : Expr) (bound : Array (Expr × Expr × Name)) : LatexPrinterM α := do
    if i == m.fields.size then return ← k bound alt
    let .lam n t b _ := alt.consumeMData | throwError "Unsupported record alternative"
    let n ← if freshNames then getUnusedName n b else pure n
    let value ← if m.projections.isEmpty then mkProjection m.value m.fields[i]!
      else pure m.projections[i]!
    unless ← isDefEq (← inferType value) t do
      throwError "Constructor pattern projection has an incompatible type"
    withLetDecl n t value fun x =>
      go (i + 1) (b.instantiate1 x) (bound.push (x, value, m.fields[i]!))

/-- Presentation policy for a checked constructor pattern. The core supplies
neither tuple typography nor mathematical type names. -/
abbrev BinderPatternPrinterCallback := BinderPattern → Array Expr → LatexPrinterM Tex
unsafe def initBinderPatternPrinter : IO (Hook BinderPatternPrinterCallback) :=
  Hook.init { name := `print_binder_pattern, valueTypeName := ``BinderPatternPrinterCallback }
@[init initBinderPatternPrinter] opaque binderPatternPrinter : Hook BinderPatternPrinterCallback

/-- Optional checked change of representation, supplied by a presentation layer. -/
abbrev BinderPatternSourceCallback := Expr → MetaM (Option Expr)
unsafe def initBinderPatternSource : IO (Hook BinderPatternSourceCallback) :=
  Hook.init { name := `print_binder_source, valueTypeName := ``BinderPatternSourceCallback }
@[init initBinderPatternSource] opaque binderPatternSource : Hook BinderPatternSourceCallback

/-- Local pattern trees retain grouping independently of their TeX spelling. -/
initialize binderPatterns : EnvExtension (NameMap (BinderPattern × Array Expr)) ←
  registerEnvExtension (pure {})

/-- Fold an initial constructor pattern into an existing binder's presentation.
Independent receiver uses and dependent parameter types keep the let. Proof
fields remain certified by the receiver's displayed type; computational fields
must all have explicit names. -/
partial def withInitialBinderPatterns (body : Expr) (parameters : Array Expr)
    (k : Expr → LatexPrinterM α) : LatexPrinterM α := do
  let some printer ← binderPatternPrinter.get | return ← k body
  let some m ← recordMatch? body.consumeMData | return ← k body
  let receiver? ← if m.value.isFVar then pure (some m.value) else do
    let some source ← binderPatternSource.get | pure none
    source m.value
  let some receiver := receiver? | return ← k body
  let .fvar id := receiver | return ← k body
  unless parameters.contains receiver do return ← k body
  -- An explicitly chosen name takes precedence over automatic destructuring.
  if (← lookup (`localName ++ id.name)).isSome then return ← k body
  if m.alternative.containsFVar id then return ← k body
  for p in parameters do
    if (← inferType p).containsFVar id then return ← k body
  let complete ← lambdaTelescope m.alternative fun xs result => do
    let mut visible := 0
    for x in xs do
      unless ← isProof x do
        let n := (← x.fvarId!.getDecl).userName
        if n.isAnonymous || n == `_ ||
            !result.containsFVar x.fvarId! then return false
        visible := visible + 1
    return visible > 0
  unless complete do return ← k body
  withRecordFields m fun fields rest => do
    let visible ← fields.filterMapM fun (x, _, _) => do
      return if ← isProof x then none else some x
    withInitialBinderPatterns rest (parameters ++ visible) fun rest => do
      let all := fields.map (·.1)
      let tex ← printer m.shape all
      let env := binderPatterns.modifyState (← getEnv)
        (fun patterns => patterns.insert id.name (m.shape, all))
      let env := views.addEntry env (`localName ++ id.name, {kind := "symbol", tex := tex.plain})
      let env := localPresentation.modifyState env
        (·.insert (`localName ++ id.name) tex)
      withEnv env <| k rest

/-- Projection chains for inherited records retain the original bundle as the
receiver. General subrecords are not erased. -/
partial def parentReceiver (e : Expr) : MetaM Expr := do
  let env ← getEnv
  if let .const n _ := e.getAppFn then
    if let some pi := env.getProjectionFnInfo? n then
      let ctor ← getConstInfoCtor pi.ctorName
      let fields := getStructureFields env ctor.induct
      if let some field := fields[pi.i]? then
        if (isSubobjectField? env ctor.induct field).isSome then
          if let some receiver := e.getAppArgs[pi.numParams]? then return ← parentReceiver receiver
  return e


elab "print_layout " id:ident " as " kind:str &"label" label:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  addView (`layout ++ n) {kind := kind.getString, tex := label.getString}

elab "print_preamble " tex:str : command =>
  addView `_preamble {kind := "preamble", tex := tex.getString}

elab "print_glyph " char:str " := " tex:str : command =>
  addView (`glyph ++ Name.mkSimple char.getString) {kind := "glyph", tex := tex.getString}

/-- An authored explanation attached to the first visible use of a TeX
notation. The trigger is presentation text, not a Lean declaration identity. -/
elab "print_convention " trigger:str " := " explanation:str : command => do
  if trigger.getString.isEmpty then
    throwError "A notation convention needs a nonempty trigger"
  addView (`convention ++ Name.mkSimple trigger.getString)
    {kind := "convention", tex := explanation.getString}

elab "print_html_macro " macroName:str " := " replacement:str : command =>
  addView (`htmlMacro ++ Name.mkSimple macroName.getString)
    {kind := "htmlMacro", tex := replacement.getString}

/-- Optional presentation callback; the core supplies no binding typography. -/
abbrev BindingPrinterCallback := Expr → LatexPrinterM Tex
unsafe def initBindingPrinter : IO (Hook BindingPrinterCallback) :=
  Hook.init { name := `print_binding, valueTypeName := ``BindingPrinterCallback }
@[init initBindingPrinter] opaque bindingPrinter : Hook BindingPrinterCallback

def renderBinding (x : Expr) : LatexPrinterM Tex := do
  profilePrinterM "LeanPrint.binding" (← getOptions) do
    match ← bindingPrinter.get with
    | some printer => printer x
    | none =>
      let type ← inferType x
      -- These ordinary element domains are in Lean core. Other types keep
      -- their type-annotation syntax unless a domain profile says otherwise.
      let separator := if type.isConstOf ``Nat || type.isConstOf ``Int then " \\in " else " : "
      return (← textOf x) ++ separator ++ (← textOf type)

/-- A presentation layer may certify that a proposition can serve as a
restricted binding for one local variable. The exporter retains the full tree. -/
structure RestrictionPresentation where
  binder : FVarId
  /-- Ordered variables introduced together by a certified full binding. -/
  binders : Array FVarId := #[]
  /-- A full binding, including its domain, certified by the mathematical profile. -/
  replacement : Option Tex := none

abbrev RestrictionBinderCallback := Expr → LatexPrinterM (Option RestrictionPresentation)
unsafe def initRestrictionBinder : IO (Hook RestrictionBinderCallback) :=
  Hook.init { name := `print_restriction, valueTypeName := ``RestrictionBinderCallback }
@[init initRestrictionBinder] opaque restrictionBinder : Hook RestrictionBinderCallback


/-- Optional domain-supplied grouping of a sequence. Each group retains every
source expression; a printer supplies typography without rewriting the terms. -/
structure SequencePresentation where
  sources : Array Expr
  printed : LatexData

abbrev SequencePresentationCallback := Expr → LatexPrinterM (Option (Array SequencePresentation))
unsafe def initSequencePresentation : IO (Hook SequencePresentationCallback) :=
  Hook.init { name := `print_sequence, valueTypeName := ``SequencePresentationCallback }
@[init initSequencePresentation] opaque sequencePresentation : Hook SequencePresentationCallback

/-- A certified conjunction of adjacent propositions with the same telescope.
The original propositions remain available to every exporter consumer. -/
structure QuantifiedChainPresentation where
  count : Nat
  merged : Expr
  printed : LatexData

abbrev QuantifiedChainPresentationCallback := Array Expr → LatexPrinterM (Option QuantifiedChainPresentation)
unsafe def initQuantifiedChainPresentation : IO (Hook QuantifiedChainPresentationCallback) :=
  Hook.init { name := `print_quantified_chain, valueTypeName := ``QuantifiedChainPresentationCallback }
@[init initQuantifiedChainPresentation] opaque quantifiedChainPresentation : Hook QuantifiedChainPresentationCallback

/-- Domain printers can expose a predicate binder without teaching exporters
about mathematical constants. The suffix is attached to the opened variable. -/
structure PredicateScope where
  predicate : Expr
  label : String
  binderSuffix : Tex
  kind : Core.ScopeKind := .custom

abbrev PredicateScopeCallback := Expr → LatexPrinterM (Option PredicateScope)
unsafe def initPredicateScope : IO (Hook PredicateScopeCallback) :=
  Hook.init { name := `print_predicate_scope, valueTypeName := ``PredicateScopeCallback }
@[init initPredicateScope] opaque predicateScope : Hook PredicateScopeCallback

/-- Optional domain-owned expansion of a definition as a binder and conditions. -/
abbrev DefinitionScopeCallback := Expr → LatexPrinterM (Option PredicateScope)
unsafe def initDefinitionScope : IO (Hook DefinitionScopeCallback) :=
  Hook.init { name := `print_definition_scope, valueTypeName := ``DefinitionScopeCallback }
@[init initDefinitionScope] opaque definitionScope : Hook DefinitionScopeCallback

/-- Optional description of the complete defining RHS. Invoked only at that
root, never inherited by recursive mathematical/type printing. The expression
and its references remain the authority; this callback selects its display. -/
abbrev DefinitionPresentationCallback := Expr → LatexPrinterM (Option LatexData)
unsafe def initDefinitionPresentation : IO (Hook DefinitionPresentationCallback) :=
  Hook.init { name := `print_definition_presentation, valueTypeName := ``DefinitionPresentationCallback }
@[init initDefinitionPresentation] opaque definitionPresentation : Hook DefinitionPresentationCallback


/-- Domain-owned compact presentation of a consecutive binder block. Original
binders remain in the export; consumers may display this certified grouping. -/
structure BinderGroupPresentation where
  start : Nat
  count : Nat
  tex : Tex
abbrev BinderGroupPresentationCallback := Array (Expr × Bool) → LatexPrinterM (Array BinderGroupPresentation)
unsafe def initBinderGroupPresentation : IO (Hook BinderGroupPresentationCallback) :=
  Hook.init { name := `print_binder_group, valueTypeName := ``BinderGroupPresentationCallback }
@[init initBinderGroupPresentation] opaque binderGroupPresentation : Hook BinderGroupPresentationCallback

/-- Optional identity certificate for names actually introduced by a compact
binder group. Kept separate from the stable group record so existing imported
callbacks retain their constructor ABI. Empty means no additional names. -/
abbrev BinderGroupIntroductionsCallback := Array (Expr × Bool) →
  BinderGroupPresentation → LatexPrinterM (Array FVarId)
unsafe def initBinderGroupIntroductions : IO (Hook BinderGroupIntroductionsCallback) :=
  Hook.init { name := `print_binder_introductions, valueTypeName := ``BinderGroupIntroductionsCallback }
@[init initBinderGroupIntroductions] opaque binderGroupIntroductions : Hook BinderGroupIntroductionsCallback

/-- Explicit domain-owned unfolding for logical presentation. -/
abbrev StructuralExpansionCallback := Expr → MetaM (Option Expr)
unsafe def initStructuralExpansion : IO (Hook StructuralExpansionCallback) :=
  Hook.init { name := `print_structural_expansion, valueTypeName := ``StructuralExpansionCallback }
@[init initStructuralExpansion] opaque structuralExpansion : Hook StructuralExpansionCallback

/-- Exact declarations registered as presentation callbacks in this environment.
Their types or names alone do not make a declaration presentation machinery. -/
def presentationCallbackDeclarations (env : Environment) : Array Name :=
  #[namePrinter.snapshot env, binderPatternPrinter.snapshot env,
    binderPatternSource.snapshot env, bindingPrinter.snapshot env,
    restrictionBinder.snapshot env, sequencePresentation.snapshot env,
    quantifiedChainPresentation.snapshot env, predicateScope.snapshot env,
    definitionScope.snapshot env, definitionPresentation.snapshot env, binderGroupPresentation.snapshot env,
    binderGroupIntroductions.snapshot env, structuralExpansion.snapshot env].flatMap (·.map (·.declaration))

/-- Capture imported and current-module annotation metadata without retaining an
Environment. This also survives importing an exported document selection. -/
private def captureAttributeMap (attr : ParametricAttribute View)
    (env : Environment) : NameMap View := Id.run do
  let mut result := {}
  for index in [:env.header.modules.size] do
    for (name, view) in attr.ext.getModuleEntries env index do
      result := result.insert name view
  for (name, view) in attr.ext.getState env |>.2 do
    result := result.insert name view
  return result

/-- Global declaration annotations visible at the end of a document. Unlike a
selection-time profile, this deliberately includes annotations registered
after an earlier `#render`. The host chooses which context it wants. -/
def captureDocumentAttributes (env : Environment) : AttributeSnapshot := {
  names := captureAttributeMap texName env
  notations := captureAttributeMap texNotation env
}

/-- Portable selection-time profile state. Callback code remains in ordinary
Lean declarations; snapshots contain only names, priorities and annotation data. -/
structure ProfileSnapshot where
  attributes : AttributeSnapshot := {}
  namePrinter : Array HookEntry := #[]
  binderPatternPrinter : Array HookEntry := #[]
  binderPatternSource : Array HookEntry := #[]
  bindingPrinter : Array HookEntry := #[]
  restrictionBinder : Array HookEntry := #[]
  sequencePresentation : Array HookEntry := #[]
  quantifiedChainPresentation : Array HookEntry := #[]
  predicateScope : Array HookEntry := #[]
  definitionScope : Array HookEntry := #[]
  definitionPresentation : Array HookEntry := #[]
  binderGroupPresentation : Array HookEntry := #[]
  structuralExpansion : Array HookEntry := #[]
  binderGroupIntroductions : Array HookEntry := #[]
  deriving Inhabited

def captureProfileSnapshot (env : Environment) : ProfileSnapshot := {
  attributes := (capturedAttributes.getState env).getD {
    names := captureAttributeMap texName env
    notations := captureAttributeMap texNotation env }
  namePrinter := namePrinter.snapshot env
  binderPatternPrinter := binderPatternPrinter.snapshot env
  binderPatternSource := binderPatternSource.snapshot env
  bindingPrinter := bindingPrinter.snapshot env
  restrictionBinder := restrictionBinder.snapshot env
  sequencePresentation := sequencePresentation.snapshot env
  quantifiedChainPresentation := quantifiedChainPresentation.snapshot env
  predicateScope := predicateScope.snapshot env
  definitionScope := definitionScope.snapshot env
  definitionPresentation := definitionPresentation.snapshot env
  binderGroupPresentation := binderGroupPresentation.snapshot env
  structuralExpansion := structuralExpansion.snapshot env
  binderGroupIntroductions := binderGroupIntroductions.snapshot env
}

/-- Restore exact active callbacks and annotations for one selected occurrence.
Lookup absence is authoritative, so later annotations cannot leak backward. -/
def restoreProfileSnapshot (env : Environment) (snapshot : ProfileSnapshot) : CoreM Environment := do
  let env ← namePrinter.restore env snapshot.namePrinter
  let env ← binderPatternPrinter.restore env snapshot.binderPatternPrinter
  let env ← binderPatternSource.restore env snapshot.binderPatternSource
  let env ← bindingPrinter.restore env snapshot.bindingPrinter
  let env ← restrictionBinder.restore env snapshot.restrictionBinder
  let env ← sequencePresentation.restore env snapshot.sequencePresentation
  let env ← quantifiedChainPresentation.restore env snapshot.quantifiedChainPresentation
  let env ← predicateScope.restore env snapshot.predicateScope
  let env ← definitionScope.restore env snapshot.definitionScope
  let env ← definitionPresentation.restore env snapshot.definitionPresentation
  let env ← binderGroupPresentation.restore env snapshot.binderGroupPresentation
  let env ← structuralExpansion.restore env snapshot.structuralExpansion
  let env ← binderGroupIntroductions.restore env snapshot.binderGroupIntroductions
  return capturedAttributes.modifyState env fun _ => some snapshot.attributes

end LeanPrint
