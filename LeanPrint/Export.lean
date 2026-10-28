import LeanPrint.Bridge.LegacyDocument
import LeanPrint.Core.Model
import LeanPrint.Coercions
import LeanPrint.Notation
import LeanPrint.Sections
import LeanPrint.Unpack
import LeanTeX.Builtins

/-! Generic declaration export. No domain library or mathematical constant is
imported or matched here. Connective layouts are supplied by a presentation file.
Doc comments are exported as text, never evaluated as commands or mathematics. -/
open Lean Meta Elab Command LeanTeX
/-- Presentation consumers need logical structure and exact printed leaves, not
all internal implicit arguments. Full expression export remains available. -/
register_option LeanPrint.compact : Bool := {
  defValue := false
  descr := "Export presentation structure without unused internal expression trees"
}

-- Generated Lean fallbacks are a compiler-owned presentation construct. The
-- macro is needed even when only a nested fragment falls back.
print_html_macro "\\LeanCode" := "\\texttt{#1}"

/-- Explicit TeX counterpart of the compiler-owned fallback fragment. -/
private def fallbackPreamble : String :=
  "\\providecommand{\\LeanCode}[1]{\\texttt{#1}}\n"

namespace LeanPrint

/-- Declaration annotations work in the lightweight compiler, independently of
any optional mathematical profile. Domain profiles may supply richer printers. -/
latex_pp_rules (kind := const)
  | .const name levels => do
    if let some expanded ← presentationExpansion? (.const name levels) then
      return ← latexPP expanded
    let some view ← lookup name | failure
    if view.kind == "symbol" then return atom view.tex
    guard (view.kind == "template")
    if view.arity == 0 then
      if view.precedence == 1024 then return atom view.tex
      return (row view.tex).resetBP (.NonAssoc view.precedence) (.NonAssoc view.precedence)
    let expanded ← etaExpand (.const name levels)
    guard expanded.isLambda
    latexPP expanded

attribute [latex_pp app] declarationApplication

def obj (xs : List (String × Json)) : Json := Json.mkObj xs
def str (s : String) : Json := toJson s

/-- The author-written byte range is independent of generated pretty Lean. -/
def sourceSpanJson (entry : SourceEntry) : Json := obj [
  ("file", str entry.file), ("startByte", toJson entry.offset),
  ("endByte", toJson entry.endOffset), ("text", str entry.source)]

def sourceOwnerJson (entry : SourceEntry) : Json := obj [
  ("module", str entry.module),
  ("declaration", if entry.declarationName.isAnonymous then Json.null else str entry.declarationName.toString),
  ("file", str entry.file)]

/-- Lean's declaration table knows imported module ownership even when no
authored source span was captured by this package. A path is never guessed. -/
def declarationOwnerJson (env : Environment) (name : Name) : Option Json := do
  let moduleName ← if let some idx := env.getModuleIdxFor? name then
      env.allImportedModuleNames[idx.toNat]?
    else if env.mainModule.isAnonymous then none else some env.mainModule
  some <| obj [
    ("module", str moduleName.toString),
    ("declaration", str name.toString), ("file", Json.null)]

/-- A record field binder has no record receiver. Application templates belong
on projections, not on the independent fields of a record schema. -/
private def schemaFieldAlias (n : Name) : CoreM (Option View) := do
  if let some tex := (schemaFieldNames.getState (← getEnv)).find? n then
    return some {kind := "symbol", tex}
  return (← lookup n).filter fun view =>
    view.kind == "symbol" || (view.kind == "template" && view.arity == 0)

/-- Find the first unfinished mathematical slot without entering the elaborator
for every node of the exported evidence tree. Source and documentation are not
mathematical presentation fields. -/
private partial def unresolvedPresentationSlot? (j : Json) : Option (String × String) := do
  match j with
  | .obj fields =>
    for (key, value) in fields.toList do
      if ["tex", "nameTex", "bindingTex", "componentsTex", "lhs"].contains key then
        if let .str value := value then
          if hasUnresolvedTemplateSlot value then
            return (key, value)
      if let some found := unresolvedPresentationSlot? value then return found
    none
  | .arr values => values.findSome? unresolvedPresentationSlot?
  | _ => none

/-- Validate every finalized mathematical string, including schema labels that
are not produced by expression printing. Preserve the first failing field's
diagnostic while keeping successful traversal pure. -/
private def validatePresentationTeX (j : Json) : CoreM Unit := do
  if let some (key, value) := unresolvedPresentationSlot? j then
    throwError "Unresolved notation template in {key}: {value}"

partial def texFragments : Tex → Array Core.MathFragment
  | .text value => if value.isEmpty then #[] else #[.text value]
  | .fallback source presentation => #[.fallback presentation source]
  | .append left right => texFragments left ++ texFragments right
  | .reference target body =>
    let children := texFragments body
    match target.identity with
    | .constant name => #[.reference { id := referenceId name, declaration := some name.toString, occurrence := some target.occurrence } children]
    | .local id => #[.reference { id := referenceId id.name, bindingId := some id.name.toString, occurrence := some target.occurrence } children]
    | .literal _ | .expression _ => #[.group children]

def texFragmentsJson (value : Tex) : Json := toJson (texFragments value)

def renderTex (e : Expr) : LatexPrinterM Tex :=
  return (← latexPP e).render.1

def render (e : Expr) : LatexPrinterM String := return (← renderTex e).plain

def doc (n : Name) : CoreM String := do
  return (← findDocString? (← getEnv) n).getD ""

/-- Reuse an exported application argument in the same local context. We never
cross binders or expanded presentations: their expressions can have different
local names. This is deliberately not a global expression/pretty-print cache. -/
private partial def exportedArgument? (e : Expr) (j : Json) (target : Expr) : Option Json := do
  let e := e.consumeMData
  guard (e.isApp && (j.getObjValAs? String "kind").toOption == some "app")
  guard (j.getObjVal? "expandedFrom").toOption.isNone
  let fn ← (j.getObjVal? "fn").toOption
  guard ((fn.getObjValAs? String "name").toOption == e.getAppFn.constName?.map Name.toString)
  let args ← (j.getObjValAs? (Array Json) "args").toOption
  for arg in args do
    let index ← (arg.getObjValAs? Nat "index").toOption
    let value ← (arg.getObjVal? "expr").toOption
    let source ← e.getAppArgs[index]?
    if source == target then return value
    if let some found := exportedArgument? source value target then return found
  none

/-- Explicit structure unpacks are checked in each field, but displayed once at
its parameter. Unlike inferred patterns, unused named components are intentional. -/
partial def withExplicitUnpacks (body : Expr) (k : LatexPrinterM α) : LatexPrinterM α := do
  let .mdata md inner := body | return ← k
  unless md.getBool `LeanPrint.unpack false do return ← k
  let some m ← recordMatch? inner | return ← k
  unless m.value.isFVar do return ← k
  withRecordFields m (freshNames := false) fun fields rest => do
    let all := fields.map (·.1)
    let id := m.value.fvarId!
    let env := binderPatterns.modifyState (← getEnv)
      (fun patterns => patterns.insert id.name (m.shape, all))
    -- The unpack is a source-level binder introduction even when no optional
    -- profile supplies tuple typography. Keep its identities independently.
    let env ← match ← binderPatternPrinter.get with
      | none => pure env
      | some printer => do
        let tex ← printer m.shape all
        let env := views.addEntry env (`localName ++ id.name, {kind := "symbol", tex := tex.plain})
        pure <| localPresentation.modifyState env
          (·.insert (`localName ++ id.name) tex)
    withEnv env <| withExplicitUnpacks rest k

/-- A checked record pattern introduces its component FVars alongside the
receiver. Record their actual identities so the typed scope can validate uses
of components in the rewritten body. -/
partial def patternSourceEntries (x : Expr) (seen : Array Name := #[]) :
    LatexPrinterM (Array Json) := do
  unless x.isFVar do return #[]
  if seen.contains x.fvarId!.name then return #[]
  let some (_, components) := (binderPatterns.getState (← getEnv)).find? x.fvarId!.name
    | return #[]
  let seen := seen.push x.fvarId!.name
  let mut entries := #[]
  for component in components do
    let decl ← component.fvarId!.getDecl
    entries := entries.push <| obj [("id", str component.fvarId!.name.toString),
      ("name", str decl.userName.toString)]
    entries := entries ++ (← patternSourceEntries component seen)
  return entries

/-- Generated Lean evidence keeps proof arguments visible. The ordinary Lean
pretty printer omits them by default, which can erase a source-written proof
such as `d.coefficients.epsilon_pos` from a mathematical fallback. -/
def generatedLeanSource (e : Expr) : LatexPrinterM String := do
  profilePrinterM "LeanPrint.leanSource" (← getOptions) do
    return (← withOptions (·.setBool `pp.proofs true) <| PrettyPrinter.ppExpr e).pretty

mutual
partial def expression (e : Expr) (needsTex : Bool := true)
    (rootPresentation : Option LatexData := none) : LatexPrinterM Json := do
  profilePrinterM "LeanPrint.expression" (← getOptions) do
    if let .mdata md inner := e then
      if md.getBool `LeanPrint.unpack false then
        if let some m ← recordMatch? inner then
          if m.value.isFVar then
            if let some (_, fields) := (binderPatterns.getState (← getEnv)).find? m.value.fvarId!.name then
              return ← expression (m.alternative.beta fields) needsTex
          -- An authored unpack introduces actual local identities at this point
          -- in the formula. Keep one visible group for its named components and
          -- every checked component ID (including `_` intermediates) as sources.
          -- The expression body is elaborated in this same local context.
          return ← withRecordFields m (freshNames := false) fun fields body => do
            let mut sources := #[]
            let mut shown : Array Tex := #[]
            for (x, value, field) in fields do
              let decl ← x.fvarId!.getDecl
              sources := sources.push <| obj [
                ("id", str x.fvarId!.name.toString),
                ("name", str decl.userName.toString),
                ("field", str field.toString)]
              -- Wildcards receive hygienic field-shaped kernel names. They are
              -- not source-written component captions.
              if !decl.userName.isAnonymous && decl.userName != `_ &&
                  decl.userName == decl.userName.simpMacroScopes then
                shown := shown.push <|
                  (← renderTex x) ++ ":=" ++ (← renderTex value)
            let receiverTex ← renderTex m.value
            let display := if shown.isEmpty then
              ("\\text{unpack }" : Tex) ++ receiverTex
              else Tex.intercalate ",\\;" shown
            let sourceBinding := obj [
              ("id", str ""), ("name", str ""),
              ("nameTex", str ""),
              ("type", ← expression (← inferType m.value) false),
              ("bindingTex", str display.plain),
              ("bindingFragments", texFragmentsJson display),
              ("sources", toJson sources),
              ("isProp", toJson false), ("instance", toJson false)]
            let result := obj [
              ("kind", str "destructure"),
              ("receiver", ← expression m.value false),
              ("bindings", toJson #[sourceBinding]),
              ("body", ← expression body false),
              ("references", toJson ((Lean.collectFVars {} e).fvarIds.map (·.name.toString)))]
            if LeanPrint.compact.get (← getOptions) && !needsTex then
              return result.setObjVal! "tex" (str "") |>.setObjVal! "display" (toJson false)
            let printed ← latexPP e
            let (printedTex, printedSize) := printed.render
            let result := result.setObjVal! "tex" (str printedTex.plain)
              |>.setObjVal! "fragments" (texFragmentsJson printedTex)
              |>.setObjVal! "display" (toJson (decide (printedSize > 1)))
            if printedTex.hasFallback then
              return result.setObjVal! "leanSource" (str (← generatedLeanSource e))
                |>.setObjVal! "fallbackSources" (toJson printedTex.fallbackSources)
            return result
    let mut j ← expressionCore e
    -- Keep free-variable identity even when compact mode omits ordinary
    -- application arguments. A renderer must never guess dependencies from TeX.
    let references := (Lean.collectFVars {} e).fvarIds.map (·.name.toString)
    j := j.setObjVal! "references" (toJson references)
    if let some identify ← restrictionBinder.get then
      if let some restriction ← identify e then
        j := j.setObjVal! "restrictsBinder" (str restriction.binder.name.toString)
        unless restriction.binders.isEmpty do
          j := j.setObjVal! "restrictsBinders" (toJson (restriction.binders.map (·.name.toString)))
        if let some replacement := restriction.replacement then
          j := j.setObjVal! "restrictedBindingTex" (str replacement.plain)
            |>.setObjVal! "restrictedBindingFragments" (texFragmentsJson replacement)
    if let some group ← sequencePresentation.get then
      if let some groups ← group e then
        let items ← groups.mapM fun item => do
          if item.sources.size == 1 then
            if let some value := exportedArgument? e j item.sources[0]! then return value
            return ← expression item.sources[0]! false
          let sources ← item.sources.mapM fun source => do
            if let some value := exportedArgument? e j source then
              if !((value.getObjValAs? String "tex").toOption.getD "").isEmpty then return value
            expression source
          let (itemTex, itemSize) := item.printed.render
          return obj [("kind", str "presentation"), ("tex", str itemTex.plain),
            ("fragments", texFragmentsJson itemTex),
            ("display", toJson (decide (itemSize > 1))), ("sources", toJson sources)]
        j := j.setObjVal! "sequenceItems" (toJson items)
    -- A lambda can be the final formula of a logical let. The logical tree does
    -- not decompose arbitrary functions, so its own TeX must remain available
    -- even when a parent requested compact expression evidence.
    let structural := ["forall", "scope", "let", "destructure"].contains ((j.getObjValAs? String "kind").toOption.getD "") ||
      ["binder", "sequence", "alternatives", "equivalence"].contains ((j.getObjValAs? String "layout").toOption.getD "")
    if LeanPrint.compact.get (← getOptions) && !needsTex && structural &&
        !(j.getObjVal? "restrictsBinder").isOk then
      return j.setObjVal! "tex" (str "") |>.setObjVal! "display" (toJson false)
    let printed ← match rootPresentation with
      | some printed => withReference e printed
      | none => latexPP e
    let (printedTex, printedSize) := printed.render
    j := j.setObjVal! "tex" (str printedTex.plain)
      |>.setObjVal! "fragments" (texFragmentsJson printedTex)
      |>.setObjVal! "display" (toJson (decide (printedSize > 1)))
    j := if (match e with | .mdata md _ => md.getBool `LeanPrint.explicitType false | _ => false) then
      j.setObjVal! "typedTex" (str printedTex.plain) else j
    if printedTex.hasFallback then
      let source ← generatedLeanSource e
      j := j.setObjVal! "leanSource" (str source)
        |>.setObjVal! "fallbackSources" (toJson printedTex.fallbackSources)
    return j

partial def expressionCore (e : Expr) : LatexPrinterM Json := do
  profilePrinterM "LeanPrint.structure" (← getOptions) do
    -- An explicit expansion affects logical layout as well as the printed leaf:
    -- binders and conjunctions inside a named predicate remain document structure.
    if let some expanded ← presentationExpansion? e then
      return (← expressionCore expanded).setObjVal! "expandedFrom"
        (str (e.getAppFn.constName?.getD .anonymous).toString)
    if let some expand ← structuralExpansion.get then
      if let some expanded ← expand e then
        return (← expressionCore expanded).setObjVal! "expandedFrom"
          (str (e.getAppFn.constName?.getD .anonymous).toString)
    if let some describe ← predicateScope.get then
      if let some scope ← describe e then
        let ty ← inferType scope.predicate
        let .forallE name type _ _ := ty | throwError "Predicate scope expects a function"
        let name := if scope.predicate.isLambda then scope.predicate.bindingName! else name
        return ← withLocalDeclD name type fun x => do
          let binderTex := (← renderTex x) ++ " " ++ scope.binderSuffix
          return obj [("kind", str "scope"), ("label", str scope.label),
            ("scopeKind", toJson scope.kind),
            ("id", str x.fvarId!.name.toString),
            ("bindingTex", str binderTex.plain),
            ("bindingFragments", texFragmentsJson binderTex),
            ("body", ← expression (scope.predicate.beta #[x]) false)]
    match e with
    | .mdata _ e => expressionCore e
    | .lit (.natVal n) => return obj [("kind", str "nat"), ("value", toJson n)]
    | .lit (.strVal s) => return obj [("kind", str "string"), ("value", str s)]
    | .const n _ => return obj [("kind", str "const"), ("name", str n.toString)]
    | .fvar id =>
      let d ← id.getDecl
      return obj [("kind", str "var"), ("name", str d.userName.toString), ("id", str id.name.toString)]
    | .sort l =>
      let name := match l.normalize with
        | .zero => "Prop"
        | .succ _ => "Type"
        | _ => "Sort"
      return obj [("kind", str "sort"), ("name", str name)]
    | .app .. =>
      if let some m ← recordMatch? e then
        return ← withRecordFields m fun bound body => do
          let bindings ← bound.mapM fun (x, value, field) => do
            let d ← x.fvarId!.getDecl
            return obj [("name", str d.userName.toString), ("nameTex", str (← render x)),
              ("id", str x.fvarId!.name.toString),
              ("field", str field.toString), ("isProp", toJson (← isProp d.type)),
              ("value", ← expression value), ("type", ← expression d.type)]
          return obj [("kind", str "destructure"), ("value", ← expression m.value),
            ("bindings", toJson bindings), ("body", ← expression body false)]
      let f := e.getAppFn
      let args := e.getAppArgs
      let view ← lookup (`layout ++ (f.constName?.getD .anonymous))
      let compact := LeanPrint.compact.get (← getOptions)
      let relation := [``Membership.mem, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne].contains (f.constName?.getD .anonymous)
      if compact && view.isNone && !relation then
        let info ← getFunInfoNArgs f args.size
        let mut instanceArgs := #[]
        for i in [:args.size] do
          if info.paramInfo[i]?.any (·.binderInfo.isInstImplicit) then
            let a := args[i]!
            let references := (Lean.collectFVars {} a).fvarIds.map (·.name.toString)
            let instanceEvidence := obj [("kind", str "instance"),
              ("leanSource", str (← generatedLeanSource a)),
              ("constant", str (a.getAppFn.constName?.getD .anonymous).toString),
              ("references", toJson references)]
            instanceArgs := instanceArgs.push <| obj [("index", toJson i),
              ("explicit", toJson false), ("instance", toJson true),
              ("expr", instanceEvidence)]
        return obj [("kind", str "app"), ("fn", obj [("kind", str "const"), ("name", str (f.constName?.getD .anonymous).toString)]),
          ("args", toJson instanceArgs), ("layout", str ""), ("label", str "")]
      let info ← getFunInfoNArgs f args.size
      let mut out := #[]
      for i in [:args.size] do
        let a := args[i]!
        let pi := info.paramInfo[i]?
        if pi.any (·.binderInfo.isInstImplicit) then
          -- Instances can change mathematical meaning (for example two norms on
          -- one carrier). Keep their exact elaborated identity as evidence even
          -- though they are not ordinary visible application arguments.
          let pretty ← generatedLeanSource a
          let references := (Lean.collectFVars {} a).fvarIds.map (·.name.toString)
          let instanceEvidence := obj [("kind", str "instance"), ("leanSource", str pretty),
            ("constant", str (a.getAppFn.constName?.getD .anonymous).toString),
            ("references", toJson references)]
          out := out.push <| obj [("index", toJson i), ("explicit", toJson false),
            ("instance", toJson true), ("expr", instanceEvidence)]
          continue
        if ← isProof a then continue
        if compact && pi.any (fun p => !p.binderInfo.isExplicit) then continue
        -- Relations need operand identity/explicit-type metadata for restricted
        -- binders. Their full formula is printed once below, not per operand too.
        let value ← if compact && relation && view.isNone then do
            let value ← match a.consumeMData with
              | .fvar id => pure (obj [("kind", str "var"), ("id", str id.name.toString)])
              | _ => pure (obj [("kind", str "operand")])
            let typed := match a with
              | .mdata md _ => md.getBool `LeanPrint.explicitType false
              | _ => false
            if typed then
              pure (value.setObjVal! "typedTex" (str (← render a)))
            else pure value
          else expression a false
        out := out.push <| obj [("index", toJson i),
          ("explicit", toJson (pi.all (·.binderInfo.isExplicit))), ("expr", value)]
      let fn ← if compact then pure (obj [("kind", str "const"), ("name", str (f.constName?.getD .anonymous).toString)]) else expression f
      return obj [("kind", str "app"), ("fn", fn), ("args", toJson out),
        ("layout", str (view.map (·.kind) |>.getD "")),
        ("label", str (view.map (·.tex) |>.getD ""))]
    | .forallE .. | .lam .. => binderExpression e e.isLambda #[]
    | .letE n t v b _ =>
      let value ← expression v
      let ty ← expression t
      let n ← getUnusedName n b
      -- Presentation retains the defining value even for nondependent source lets.
      withLetDecl n t v fun x => do
        return obj [("kind", str "let"), ("name", str n.toString),
          ("id", str x.fvarId!.name.toString),
          ("nameTex", str (← render x)), ("type", ty), ("value", value),
          ("isProp", toJson (← isProp t)), ("instance", toJson false),
          ("body", ← expression (b.instantiate1 x) false)]
    | .proj n i e =>
      return obj [("kind", str "projection"), ("structure", str n.toString),
        ("index", toJson i), ("expr", ← expression e)]
    | _ => throwError "Unsupported expression in declaration export: {e}"
/-- Check a profile-owned group certificate against the actual typed block and
its rendered reference identities, without deriving binders from TeX spelling. -/
private partial def certifiedGroupIntroductions (bound : Array (Expr × Bool))
    (group : BinderGroupPresentation) : LatexPrinterM (Array FVarId) := do
  -- Without typed fragments a certificate cannot establish visible identity.
  unless (← getOptions).getBool `LeanTeX.navigation false do return #[]
  let ids ← match ← binderGroupIntroductions.get with
    | some certify => certify bound group
    | none => pure #[]
  unless group.count > 0 && group.start + group.count <= bound.size do
    throwError "Invalid certified binder group range"
  let block := bound.extract group.start (group.start + group.count)
  let owners := block.map (·.1.fvarId!)
  let view := obj [("tex", str group.tex.plain), ("fragments", texFragmentsJson group.tex)]
  for id in ids do
    unless owners.contains id do throwError "Binder group certifies an identity outside its source block"
    unless Document.referencesTypedDisplayedBinding view id.name.toString do
      throwError "Binder group certificate has no typed introduction reference"
  return ids

/-- Typed uses in a group require names but never certify introductions. -/
private partial def groupReferencedBindings (bound : Array (Expr × Bool))
    (group : BinderGroupPresentation) : Array FVarId := Id.run do
  let view := obj [("tex", str group.tex.plain), ("fragments", texFragmentsJson group.tex)]
  return (bound.extract group.start (group.start + group.count)).filterMap fun (x, _) =>
    if Document.referencesTypedDisplayedBinding view x.fvarId!.name.toString then
      some x.fvarId! else none

/-- Ordinary source variables and every identity mentioned by a proposed group
need actual source-owned introduction certificates. Otherwise use the individual
binder path; a condition such as n > 0 cannot introduce n merely by using it. -/
private partial def groupIntroductionsComplete (bound : Array (Expr × Bool))
    (group : BinderGroupPresentation) (introduced : Array FVarId) : MetaM Bool := do
  for id in groupReferencedBindings bound group do
    unless introduced.contains id do return false
  for (x, _) in bound.extract group.start (group.start + group.count) do
    let declaration ← x.fvarId!.getDecl
    unless declaration.binderInfo.isInstImplicit || (← isProof x) do
      unless introduced.contains x.fvarId! do return false
  return true

/-- Open a consecutive binder block before choosing its presentation, so a
pattern may name any parameter in the block, not only the last one. -/
partial def binderExpression (e : Expr) (isLambda : Bool)
    (bound : Array (Expr × Bool)) : LatexPrinterM Json := do
  if e.isLambda == isLambda then
    match e with
    | .forallE n t b bi | .lam n t b bi =>
      -- Unprinted implication witnesses must not reserve mathematical names.
      let n ← getUnusedName (if (← isProp t) && !b.hasLooseBVar 0 then `_hyp else n) b
      return ← withLocalDecl n bi t fun x =>
        binderExpression (b.instantiate1 x) isLambda (bound.push (x, b.hasLooseBVar 0))
    | _ => pure ()
  openedBinderExpression e isLambda bound

/-- Shared opened-telescope binding contract, including declaration aliases. -/
partial def openedBinderExpression (e : Expr) (isLambda : Bool)
    (bound : Array (Expr × Bool)) : LatexPrinterM Json := do
  withInitialBinderPatterns e (bound.map (·.1)) fun body => do
    let groups ← if isLambda || !(← getOptions).getBool `LeanTeX.navigation false then pure #[] else
      match ← binderGroupPresentation.get with
      | some present => present bound
      | none => pure #[]
    let mentioned := groups.flatMap (groupReferencedBindings bound)
    let groups ← groups.mapM fun group => do
      return (group, ← certifiedGroupIntroductions bound group)
    let groups ← groups.filterM fun (group, introduced) =>
      groupIntroductionsComplete bound group introduced
    let certified := groups.flatMap (·.2)
    let mut result ← expression body false
    for i in (List.range bound.size).reverse do
      let (x, dependent) := bound[i]!
      let d ← x.fvarId!.getDecl
      let prop ← isProp d.type
      -- Only proof-independent implications omit their witness binding.
      -- Dependent proof indices remain named in compact forall scopes as well
      -- as lambdas (e.g. existential proof witnesses).
      let binding ← if LeanPrint.compact.get (← getOptions) && prop && !dependent && !isLambda && !certified.contains x.fvarId! && !mentioned.contains x.fvarId! then
          pure (Tex.text "")
        else renderBinding x
      result := obj [("kind", str (if isLambda then "lambda" else "forall")),
        ("name", str d.userName.toString), ("id", str x.fvarId!.name.toString),
        ("type", ← expression d.type), ("isProp", toJson prop),
        ("implicit", toJson (!d.binderInfo.isExplicit)), ("nameTex", str (← render x)),
        ("instance", toJson d.binderInfo.isInstImplicit), ("dependent", toJson dependent),
        ("displayIndex", toJson (certified.contains x.fvarId! || mentioned.contains x.fvarId!)),
        ("bindingTex", str binding.plain),
        ("bindingFragments", texFragmentsJson binding),
        ("sources", toJson (← patternSourceEntries x)), ("body", result)]
      if let some (group, introduced) := groups.find? (fun (group, _) => group.start == i) then
        result := result.setObjVal! "binderGroup" (obj [
          ("count", toJson group.count), ("tex", str group.tex.plain),
          ("introduced", toJson (introduced.map (·.name.toString))),
          ("fragments", texFragmentsJson group.tex)])
    return result

end

def parameter (x : Expr) (field : Bool := false) (displayIndex : Bool := false) : LatexPrinterM Json := do
  profilePrinterM "LeanPrint.parameter" (← getOptions) do
    let d ← x.fvarId!.getDecl
    let prop ← isProp d.type
    let compact := LeanPrint.compact.get (← getOptions)
    let binding ← if compact && prop && !displayIndex then pure (Tex.text "") else renderBinding x
    return obj [("name", str d.userName.toString), ("id", str x.fvarId!.name.toString),
      ("nameTex", str (← render x)), ("bindingTex", str binding.plain),
      ("bindingFragments", texFragmentsJson binding),
      ("sources", toJson (← patternSourceEntries x)),
      ("type", ← expression d.type (!field || !prop)),
      ("isProp", toJson prop), ("instance", toJson d.binderInfo.isInstImplicit),
      ("proofIndex", toJson (displayIndex && prop)),
      ("displayIndex", toJson displayIndex)]

/-- Presentation-only stable grouping. A parameter may cross a proof binder
only if its type does not depend on that proof (including local definitions).
`uses` includes the defining value/result type or the structure's field types.
Without that information, conservatively treat every parameter as used. -/
def contextParameters (xs : Array Expr) (uses : Array Expr := xs)
    (displayIndices : Array FVarId := #[]) : LatexPrinterM (Array Json) := do
  let mut ordered : Array Expr := #[]
  for x in xs do
    ordered := ordered.push x
    unless ← isProof x do
      let type ← inferType x
      let mut i := ordered.size - 1
      while i > 0 do
        let previous := ordered[i - 1]!
        if !(← isProof previous) || (← dependsOn type previous.fvarId!) then break
        ordered := (ordered.set! i previous).set! (i - 1) x
        i := i - 1
  unless (← getOptions).getBool `LeanTeX.navigation false do
    return ← ordered.mapM (fun x => parameter x false (displayIndices.contains x.fvarId!))
  let some present ← binderGroupPresentation.get |
    return ← ordered.mapM (fun x => parameter x false (displayIndices.contains x.fvarId!))
  let types ← ordered.mapM (fun x => do inferType x)
  let identify ← restrictionBinder.get
  let bound ← ordered.mapIdxM fun i x => do
    -- Only a certified restriction of one parameter may leave Hypotheses.
    -- Coupled conditions and proof witnesses used downstream remain separate.
    unless ← isProof x do return (x, true)
    let some identify := identify | return (x, true)
    let some restriction ← identify types[i]! | return (x, true)
    unless restriction.binders.isEmpty &&
        ordered.any (fun y => y.fvarId! == restriction.binder) do return (x, true)
    for j in [:ordered.size] do
      if ordered[j]!.fvarId! != restriction.binder && !(← isProof ordered[j]!) &&
          (← dependsOn types[i]! ordered[j]!.fvarId!) then return (x, true)
      if j != i && (← dependsOn types[j]! x.fvarId!) then return (x, true)
    if ← uses.anyM (fun value => dependsOn value x.fvarId!) then return (x, true)
    return (x, false)
  let proposed ← present bound
  let mentioned := proposed.flatMap (groupReferencedBindings bound)
  let groups ← proposed.mapM fun group => do
    return (group, ← certifiedGroupIntroductions bound group)
  let groups ← groups.filterM fun (group, introduced) =>
    groupIntroductionsComplete bound group introduced
  let certified := groups.flatMap (·.2)
  let parameters ← ordered.mapM (fun x => parameter x false
    (displayIndices.contains x.fvarId! || certified.contains x.fvarId! || mentioned.contains x.fvarId!))
  let mut displayed := #[]
  let mut i := 0
  while i < parameters.size do
    -- A destructured parameter already introduces identities through `sources`.
    -- Preserve that binding boundary instead of nesting another display group.
    if let some (group, introduced) := groups.find? (fun (g, introduced) => g.start == i && g.count > 0 &&
        !(ordered.extract i (i + g.count)).any (fun x =>
          displayIndices.contains x.fvarId! && !introduced.contains x.fvarId!) &&
        !(parameters.extract i (i + g.count)).any (fun p =>
          !((p.getObjValAs? (Array Json) "sources").toOption.getD #[]).isEmpty)) then
      displayed := displayed.push (obj [
        ("name", str ""), ("nameTex", str ""), ("bindingTex", str group.tex.plain),
        ("bindingFragments", texFragmentsJson group.tex),
        ("introduced", toJson (introduced.map (·.name.toString))),
        ("type", obj [("kind", str "presentation"), ("tex", str "")]),
        ("isProp", toJson false), ("instance", toJson false),
        ("sources", toJson (parameters.extract i (i + group.count)))])
      i := i + group.count
    else
      displayed := displayed.push parameters[i]!
      i := i + 1
  return displayed

/-- Shared declaration-role contract. Typed visible references create naming
requirements; only actual parameter introductions or genuine certificates
satisfy them. Printer-local binders are not outer declaration identities. -/
private def contextParametersForDisplayedRoles (params uses : Array Expr)
    (displayed : Array (Expr × Json × Option FVarId)) : LatexPrinterM (Array Json) := do
  let displayIndices ← params.filterMapM fun x => do
    let referenced ← displayed.anyM fun (source, part, owner) => do
      if owner == some x.fvarId! then return false
      return Document.referencesTypedDisplayedBinding part x.fvarId!.name.toString ||
        ((← dependsOn source x.fvarId!) &&
          Document.referencesDisplayedBinding part x.fvarId!.name.toString)
    return if referenced then some x.fvarId! else none
  let parameters ← contextParameters params uses displayIndices
  let candidates := params.map (·.fvarId!.name.toString)
  let introduced := parameters.flatMap fun parameter =>
    let certified := (parameter.getObjValAs? (Array String) "introduced").toOption.getD #[]
    let id := (parameter.getObjValAs? String "id").toOption.getD ""
    let namedRole := (parameter.getObjValAs? Bool "displayIndex").toOption.getD false ||
      (!((parameter.getObjValAs? Bool "isProp").toOption.getD false) &&
        !((parameter.getObjValAs? Bool "instance").toOption.getD false))
    let view := obj [("tex", (parameter.getObjVal? "bindingTex").toOption.getD Json.null),
      ("fragments", (parameter.getObjVal? "bindingFragments").toOption.getD Json.null)]
    if namedRole && !id.isEmpty && Document.referencesTypedDisplayedBinding view id then
      certified.push id else certified
  let mut views := displayed.map fun (_, part, owner) =>
    (part, match owner with | some id => #[id.name.toString] | none => #[])
  for parameter in parameters do
    let id := (parameter.getObjValAs? String "id").toOption.getD ""
    let owners := if id.isEmpty then
      (parameter.getObjValAs? (Array String) "introduced").toOption.getD #[] else #[id]
    views := views.push (obj [
      ("tex", (parameter.getObjVal? "bindingTex").toOption.getD Json.null),
      ("fragments", (parameter.getObjVal? "bindingFragments").toOption.getD Json.null)], owners)
  match Document.validateVisibleOuterBindings candidates introduced views with
  | .ok () => pure ()
  | .error message => throwError "{message}"
  return parameters

private def sameDeclaredNotation (left right : View) : Bool :=
  left.kind == right.kind && left.tex == right.tex && left.arity == right.arity &&
    left.templateArguments == right.templateArguments &&
    left.parameterNames == right.parameterNames && left.precedence == right.precedence

/-- A direct forwarding alias can reuse a short name or an authored notation.
Detect that ambiguity from declaration identities and metadata, not rendered TeX. -/
private def aliasNameCollision (fn value : Expr) : CoreM Bool := do
  unless fn.getAppArgs == value.getAppArgs do return false
  let left := fn.getAppFn.constName!
  let right := value.getAppFn.constName!
  match ← lookup left, ← lookup right with
  | none, none => return left.getString! == right.getString!
  | some l, some r => return sameDeclaredNotation l r
  | _, _ => return false

/-- Use the declaration's actual telescope to form its displayed signature. -/
partial def definitionBody (fn value : Expr) (params : Array Expr := #[])
    (aliasTargets : List Name := [])
    (relationship : Option ProjectionCoercionIdentity := none) : LatexPrinterM Json := do
  if let .lam n t b bi := value then
    let n ← getUnusedName n b
    withLocalDecl n bi t fun x => do
      definitionBody (mkApp fn x) (b.instantiate1 x) (params.push x) aliasTargets relationship
  else
    withParameterNames fn.getAppFn.constName! params do
    withInitialBinderPatterns value params fun value => do
    let originalLhs ← withOptions (suppressExpansion.set · fn.getAppFn.constName!) (renderTex fn)
    -- Disambiguate forwarding aliases without overriding the notation of an
    -- arbitrary expression that happens to produce the same mathematical text.
    if let .const target _ := value.getAppFn then
      if target != fn.getAppFn.constName! then
        let collision ← aliasNameCollision fn value
        if collision && !aliasTargets.contains target then
          if (← lookup target).isNone then
            if let some expanded ← unfoldDefinition? value (ignoreTransparency := true) then
              if expanded != value then
                return ← definitionBody fn (← Core.betaReduce expanded) params (target :: aliasTargets) relationship
          -- An explicit notation or an opaque constant is a deliberate boundary.
          -- Qualify its identity instead of replacing it by its implementation.
          let env := presentationOverrides.modifyState (← getEnv) fun state =>
            state.insert target {kind := "symbol", tex := "\\mathrm{" ++ target.toString.toLatex ++ "}"}
          return ← withEnv env <| definitionBody fn value params (target :: aliasTargets) relationship
    let mut presentation := Json.null
    if let some describe ← definitionScope.get then
      if let some scope ← describe value then
        let lam ← ensureLam scope.predicate none
        let n ← getUnusedName lam.bindingName! lam.bindingBody!
        presentation ← withLocalDecl n lam.binderInfo lam.bindingDomain! fun x =>
          withInitialBinderPatterns (lam.bindingBody!.instantiate1 x) #[x] fun body => do
            let binderTex := (← renderBinding x) ++ scope.binderSuffix
            return obj [("kind", str "scope"), ("label", str scope.label),
              ("scopeKind", toJson scope.kind),
              ("id", str x.fvarId!.name.toString),
              ("bindingTex", str binderTex.plain),
              ("bindingFragments", texFragmentsJson binderTex),
              ("sources", toJson (← patternSourceEntries x)),
              ("body", ← expression body false)]
    let relation ← match relationship with
      | none => pure Json.null
      | some identity => do
        let type ← whnfR (← inferType fn)
        let sourceType := type.getAppArgs[0]!
        let targetType := type.getAppArgs[1]!
        let map ← withLocalDeclD `self sourceType fun receiver => do
          let projected ← mkProjection receiver identity.projection.getString!.toName
          return mkAppN projected.getAppFn projected.getAppArgs.pop
        pure <| obj [
          ("family", str identity.family.toString), ("owner", str identity.owner.toString),
          ("parent", str identity.parent.toString), ("projection", str identity.projection.toString),
          ("sourceType", ← expression sourceType), ("targetType", ← expression targetType),
          ("map", ← expression map)]
    let resultType ← inferType value
    -- A description applies only to this defining root. Authored views and
    -- source-syntax metadata keep precedence over a profile description.
    let mut rootPresentation := none
    let authoredView ← match value.getAppFn with
      | .const name _ => Option.isSome <$> lookup name
      | _ => pure false
    if !value.isMData && !authoredView then
      if let some describe ← definitionPresentation.get then
        rootPresentation ← describe value
    let body ← expression value (!(← isProp value)) rootPresentation
    let result ← expression resultType
    let parameterTypes ← params.mapM (fun x => do inferType x)
    let renderedTypes ← parameterTypes.mapM (fun type => expression type)
    -- Every rendered role participates: a witness may appear only in the
    -- defining head/qualifier, a carrier, an assumption, or an authored view.
    let lhsView := obj [("tex", str originalLhs.plain),
      ("fragments", texFragmentsJson originalLhs)]
    let mut displayed : Array (Expr × Json × Option FVarId) :=
      ((#[fn, value, resultType, value] ++ parameterTypes).zip
        (#[lhsView, body, result, presentation] ++ renderedTypes)).map
          (fun (source, part) => (source, part, none))
    for x in params, type in parameterTypes do
      let printed ← renderBinding x
      displayed := displayed.push (type, obj [("tex", str printed.plain),
        ("fragments", texFragmentsJson printed)], some x.fvarId!)
    let parameters ← contextParametersForDisplayedRoles params #[value, resultType] displayed
    -- Named context parameters scope the entire defining equation. Preserve
    -- its authored head (including templates that omit proof arguments):
    -- proof irrelevance makes those omissions unambiguous once the witness is
    -- actually introduced. Rebuilding a generic head would discard notation.
    let lhs := originalLhs.plain
    return obj [("relationship", relation),
      ("presentation", presentation),
      ("parameters", toJson parameters),
      ("lhs", str lhs), ("lhsFragments", texFragmentsJson originalLhs),
      ("body", body), ("isProp", toJson (← isProp value)), ("resultType", result)]

/-- A preview is only offered for an explicit annotation. Literal reference
export never calls the mathematical declaration renderer. -/
def annotationPreview (n : Name) : MetaM String := do
  let some v ← lookup n | return ""
  if v.kind == "symbol" then return v.tex
  if v.kind != "template" then return ""
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let mut text := v.tex
    let names ← declarationParameterNames n
    let positions ← match v.templateArguments with
      | some positions => pure positions
      | none => do
        let mut selected := #[]
        for x in xs, index in [:xs.size] do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isExplicit && !(← isProp d.type) then selected := selected.push index
        pure selected
    for index in [:positions.size] do
      let x := xs[positions[index]!]!
      let d ← x.fvarId!.getDecl
      let name := names.find? (fun (j, _) => j == positions[index]!)
      text := text.replace s!"@{index}@" (name.map (·.2) |>.getD (← previewName d.userName))
    return text

/-- Open a renamed declaration's telescope once for both its structural export
and its displayed type. All occurrences retain the same free-variable identity. -/
def namedDeclarationType (n : Name) (type : Expr) : LatexPrinterM Json := do
  if (← declarationParameterNames n).isEmpty then return ← expression type false
  forallTelescope type fun xs body => withParameterNames n xs do
    let mut tail := body
    let mut bound := #[]
    for x in xs.reverse do
      bound := #[(x, tail.containsFVar x.fvarId!)] ++ bound
      tail ← mkForallFVars #[x] tail
    let result ← openedBinderExpression body false bound
    -- Alias typography decorates the shared binder tree; it never supplies a
    -- second classification/grouping implementation.
    let mut text ← render body
    tail := body
    for x in xs.reverse do
      let d ← x.fvarId!.getDecl
      let dependent := tail.containsFVar x.fvarId!
      let prop ← isProp d.type
      let binding ← renderBinding x
      let domainTex ← render d.type
      let proposition ← isProp tail
      text := if proposition then
          if prop && !dependent then
            "\\left(" ++ domainTex ++ "\\right)\\implies\\left(" ++ text ++ "\\right)"
          else "\\forall " ++ binding.plain ++ ",\\;" ++ text
        else if dependent then
          "\\prod_{" ++ binding.plain ++ "}\\left(" ++ text ++ "\\right)"
        else "\\left(" ++ domainTex ++ "\\right)\\to\\left(" ++ text ++ "\\right)"
      tail ← mkForallFVars #[x] tail
    return result.setObjVal! "tex" (str text) |>.setObjVal! "display" (toJson false)

/-- Flatten inherited parent records, retaining their actual projected expressions. -/
partial def inheritedComponents (value : Expr) (fuel : Nat := 64) : MetaM (Array (Name × Name × Expr)) := do
  if fuel == 0 then throwError "Structure inheritance exceeds the presentation limit"
  let type ← inferType value
  let name := type.getAppFn.constName!
  let env ← getEnv
  let mut result := #[]
  for field in getStructureFields env name do
    let projected ← mkProjection value field
    if (isSubobjectField? env name field).isSome then
      result := result ++ (← inheritedComponents projected (fuel - 1))
    else
      result := result.push (name, field, projected)
  return result

def declaration (n : Name) : LatexPrinterM Json := do
  profilePrinterM "LeanPrint.declaration" (← getOptions) do
    let ci ← getConstInfo n
    let env ← getEnv
    let hasPlaceholder := match ci with
      | .thmInfo info => info.value.hasSorry
      | .defnInfo info => info.value.hasSorry
      | _ => false
    let annotatedName ← annotationPreview n
    let headingName ← if annotatedName.isEmpty then
        withOptions (suppressExpansion.set · n) <| render (mkConst n (ci.levelParams.map Level.param))
      else pure annotatedName
    let leanType := (← ppExpr ci.type).pretty
    -- Definitions and structures display their parameter/field presentation below.
    -- Compact clients retain the exact Lean signature for inspection without
    -- printing a second mathematical telescope that no document consumer uses.
    let type ← if LeanPrint.compact.get (← getOptions) && !(ci matches .thmInfo _) then
        pure (obj [("kind", str "signature"), ("leanSource", str leanType),
          ("tex", str ("\\LeanCode{" ++ escapeLeanText leanType ++ "}"))])
      else namedDeclarationType n ci.type
    let mut result := [("name", str n.toString), ("nameTex", str headingName),
      ("hasNotation", toJson (!annotatedName.isEmpty)),
      ("type", type),
      ("doc", str (← doc n)), ("hasSorry", toJson hasPlaceholder), ("leanType", str leanType)]
    if let some si := getStructureInfo? env n then
      let .inductInfo ii := ci | throwError "Expected structure {n}"
      let ctor ← getConstInfoCtor ii.ctors.head!
      let content ← forallTelescope ctor.type fun xs _ => do
        let mut localEnv := env
        for i in [ctor.numParams:xs.size] do
          if let some alias ← schemaFieldAlias (n ++ si.fieldNames[i - ctor.numParams]!) then
            localEnv := views.addEntry localEnv (`localName ++ xs[i]!.fvarId!.name, alias)
        let parentVars := ((xs.extract ctor.numParams xs.size).zipIdx.filter fun (_, i) =>
          (isSubobjectField? env n si.fieldNames[i]!).isSome)
        let mut parents : Array (Expr × Name × Array (Name × Name × Expr) × String × Option Expr) := #[]
        for (x, fieldIndex) in parentVars do
          let parentType ← inferType x
          let parentName := parentType.getAppFn.constName!
          let mut components := #[]
          let mut visible := #[]
          for (owner, field, value) in (← inheritedComponents x) do
            components := components.push (owner, field, value)
            if !(← isProof value) then
              let alias ← schemaFieldAlias (owner ++ field)
              let base := alias.map (·.tex) |>.getD (field.toString false).toLatex
              let tex := if parentVars.size > 1 || si.fieldNames.contains field then
                base ++ "_{\\mathsf{" ++ parentName.getString!.toLatex ++ "}}" else base
              localEnv := inheritedNames.modifyState localEnv (·.insert value tex)
              visible := visible.push tex
          let componentsTex := if visible.isEmpty then "" else
            "(" ++ String.intercalate "," visible.toList ++ ")"
          -- The parent receiver is a projected field. Its author-supplied name
          -- takes precedence over the default tuple, while the tuple remains
          -- available as the inherited component display below.
          let alias ← schemaFieldAlias (n ++ si.fieldNames[fieldIndex]!)
          if !componentsTex.isEmpty && alias.isNone then
            localEnv := views.addEntry localEnv (`localName ++ x.fvarId!.name,
              {kind := "symbol", tex := componentsTex})
          parents := parents.push (x, parentName, components, componentsTex, alias.map fun _ => x)
        let mut unpackType := Expr.sort .zero
        for x in xs.extract ctor.numParams xs.size do
          let type ← inferType x
          if let .mdata md _ := type then
            if md.getBool `LeanPrint.unpack false then
              unpackType := type
              break
        withEnv localEnv <| withParameterNames n (xs.extract 0 ctor.numParams) <|
          withExplicitUnpacks unpackType do
          let parameterVars := xs.extract 0 ctor.numParams
          let headExpr := mkAppN (mkConst n (ci.levelParams.map Level.param)) parameterVars
          let headTex ← withOptions (suppressExpansion.set · n) (renderTex headExpr)
          let headView := obj [("tex", str headTex.plain), ("fragments", texFragmentsJson headTex)]
          let parentData ← parents.mapM fun (x, parentName, components, componentsTex, receiver) => do
            let inherited ← components.mapM fun (owner, field, value) => do
              let type ← inferType value
              return obj [("name", str field.toString), ("declarationName", str (owner ++ field).toString), ("nameTex", str (← render value)),
                ("type", ← expression type (!(← isProp type))), ("isProp", toJson (← isProp type)),
                ("parent", toJson false),
                ("doc", str (← doc (owner ++ field)))]
            let parent := obj [("name", str parentName.toString), ("type", ← expression (← inferType x)),
              ("componentsTex", str componentsTex), ("fields", toJson inherited)]
            if let some receiver := receiver then
              return parent.setObjVal! "receiver" (← expression receiver)
            return parent
          let fieldVars := xs.extract ctor.numParams xs.size
          let fieldTypes ← fieldVars.mapM (fun x => do inferType x)
          let fields ← (xs.extract ctor.numParams xs.size).mapIdxM fun i x => do
            let field := si.fieldNames[i]!
            let fi := getFieldInfo? env n field
            let j ← parameter x true
            return (j.setObjVal! "name" (str field.toString))
              |>.setObjVal! "nameTex" (str (← render x))
              |>.setObjVal! "doc" (str (← doc (fi.map (·.projFn) |>.getD (n ++ field))))
              |>.setObjVal! "parent" (toJson ((isSubobjectField? env n field).isSome))
          let mut displayed : Array (Expr × Json × Option FVarId) := #[(headExpr, headView, none)]
          for type in fieldTypes, field in fields do
            displayed := displayed.push (type, (field.getObjVal? "type").toOption.getD Json.null, none)
          for (parent, data) in parents.zip parentData do
            let (x, _, components, _, receiver) := parent
            displayed := displayed.push (← inferType x, (data.getObjVal? "type").toOption.getD Json.null, none)
            if let some receiver := receiver then
              displayed := displayed.push (receiver, (data.getObjVal? "receiver").toOption.getD Json.null, none)
            let inherited := (data.getObjValAs? (Array Json) "fields").toOption.getD #[]
            for (_, _, value) in components, field in inherited do
              displayed := displayed.push (← inferType value, (field.getObjVal? "type").toOption.getD Json.null, none)
          let parameterTypes ← parameterVars.mapM (fun x => do inferType x)
          for type in parameterTypes do
            displayed := displayed.push (type, ← expression type, none)
          for x in parameterVars, type in parameterTypes do
            let printed ← renderBinding x
            displayed := displayed.push (type, obj [("tex", str printed.plain),
              ("fragments", texFragmentsJson printed)], some x.fvarId!)
          let mut presented := #[]
          let mut i := 0
          let mut grouped := false
          while i < fields.size do
            let mut propositions := #[]
            let commonDoc := (fields[i]!.getObjValAs? String "doc").toOption.getD ""
            for j in [i:fields.size] do
              let x := fieldVars[j]!
              let p ← inferType x
              unless (← isProp p) &&
                  (fields[j]!.getObjValAs? Bool "parent").toOption == some false &&
                  (fields[j]!.getObjValAs? String "doc").toOption.getD "" == commonDoc do break
              let mut dependent := false
              for y in fieldVars[j+1:] do
                if (← inferType y).containsFVar x.fvarId! then dependent := true
              if dependent then break
              propositions := propositions.push p
            let chain ← match ← quantifiedChainPresentation.get with
              | some present => present propositions
              | none => pure none
            if let some chain := chain then
              let sources := fields.extract i (i + chain.count)
              let names := sources.map fun f => (f.getObjValAs? String "name").toOption.getD ""
              let labels := sources.map fun f => (f.getObjValAs? String "nameTex").toOption.getD ""
              let display := fields[i]!
                |>.setObjVal! "name" (str (String.intercalate ", " names.toList))
                |>.setObjVal! "nameTex" (str (String.intercalate ",\\;" labels.toList))
                |>.setObjVal! "sources" (toJson sources)
                |>.setObjVal! "type" (← expression chain.merged)
              displayed := displayed.push (chain.merged,
                (display.getObjVal? "type").toOption.getD Json.null, none)
              presented := presented.push display
              grouped := true
              i := i + chain.count
            else
              presented := presented.push fields[i]!
              i := i + 1
          let params ← contextParametersForDisplayedRoles parameterVars fieldTypes displayed
          let presentation := if grouped then [("fieldPresentation", toJson presented)] else []
          return presentation ++ [("parameters", toJson params), ("fields", toJson fields), ("parents", toJson parentData),
            ("lhs", str headTex.plain), ("lhsFragments", texFragmentsJson headTex)]
      result := result ++ [("kind", str "structure"), ("isProp", toJson (← forallTelescope ci.type fun _ t => pure t.isProp))] ++ content
    else if let .defnInfo di := ci then
      let relationship ← withProjectionCoercion? n fun view => pure view.toProjectionCoercionIdentity
      result := result ++ [("kind", str "definition"),
        ("definition", ← definitionBody (mkConst n (ci.levelParams.map Level.param)) di.value
          (relationship := relationship))]
    else if ci matches .thmInfo _ then
      result := result ++ [("kind", str "theorem")]
    else
      throwError "Expected definition, structure, or theorem: {n}"
    let htmlMacros := (views.getState (← getEnv)).toList.filterMap fun (n, v) =>
      if v.kind == "htmlMacro" then some (n.getString!, str v.tex) else none
    let output := profileit "LeanPrint.decorate" (← getOptions) fun _ =>
      Document.decorate (obj (("htmlMacros", obj htmlMacros) :: result))
    profilePrinterM "LeanPrint.validateTeX" (← getOptions) <| validatePresentationTeX output
    return output

structure Entry where
  name : Name
  title : String
  sectionTitle : String
  group : Option (String × String × String) := none
  newPage : Bool := false
  notations : Array NotationRule := #[]
  overrides : NameMap View := {}
  fieldNames : NameMap String := {}
  viewsState : NameMap View := {}
  profileSnapshot : ProfileSnapshot
  printerSnapshot : PrinterSnapshot
  /-- Instance synthesis is part of the notation context, including active scoped
  instances and erasures. Persistent maps share their unchanged structure. -/
  instanceSnapshot : Meta.Instances := {}
  deriving Inhabited

/-- Capture all presentation state at the instant an existing declaration is
selected. External document drivers should use this rather than constructing
an `Entry` with incomplete printer state. -/
def captureEntry (env : Environment) (name : Name) (title sectionTitle : String)
    (newPage : Bool := false) : Entry := {
  name, title, sectionTitle, newPage
  notations := notationRules.getState env
  overrides := presentationOverrides.getState env
  fieldNames := schemaFieldNames.getState env
  viewsState := views.getState env
  profileSnapshot := captureProfileSnapshot env
  printerSnapshot := capturePrinterSnapshot env
  instanceSnapshot := Meta.instanceExtension.getState env
}

initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.entries
    addEntryFn := Array.push
    addImportedFn := fun arrays => arrays.foldl (· ++ ·) #[]
  }
/-- Entries explicitly placed in this module, excluding imported selections. -/
initialize localEntries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.localEntries
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }
/-- Editorial items retain source order independently of the selected inventory. -/
structure DocumentNote where
  text : String
  sectionTitle : String
  deriving Inhabited

abbrev DocumentItem := Sum Entry DocumentNote

initialize documentItems : SimplePersistentEnvExtension DocumentItem (Array DocumentItem) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.documentItems
    addEntryFn := Array.push
    addImportedFn := fun arrays => arrays.foldl (· ++ ·) #[]
  }

initialize localDocumentItems : SimplePersistentEnvExtension DocumentItem (Array DocumentItem) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.localDocumentItems
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- External selectors must update the inventory and its ordered document stream. -/
def addDocumentEntry (env : Environment) (entry : Entry) : Environment :=
  localDocumentItems.addEntry (documentItems.addEntry
    (localEntries.addEntry (entries.addEntry env entry) entry) (.inl entry)) (.inl entry)
initialize curatedDocument : SimplePersistentEnvExtension Bool Bool ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.curatedDocument
    addEntryFn := fun _ b => b
    addImportedFn := fun _ => false
  }

initialize heading : SimplePersistentEnvExtension (String × Bool) (String × Bool) ←
  registerSimplePersistentEnvExtension {
    name := `LeanPrint.heading
    addEntryFn := fun _ s => s
    addImportedFn := fun _ => ("", false)
  }

elab "tex_section " title:str page:(" newpage")? : command =>
  modifyEnv fun env => heading.addEntry env (title.getString, page.isSome)

syntax (name := tex) "tex" (ppSpace str)? : attr

initialize texDecl : ParametricAttribute Entry ← registerParametricAttribute {
  name := `tex
  descr := "Include this declaration in the document, with an optional title"
  applicationTime := .afterCompilation
  getParam := fun name stx => do
    let `(attr| tex $[$title:str]?) := stx | throwError "Expected tex with an optional title"
    let sectionInfo := (← sectionHeading).getD (heading.getState (← getEnv))
    return captureEntry (← getEnv) name
      (title.map (·.getString) |>.getD name.getString!) sectionInfo.1 sectionInfo.2
  afterSet := fun name entry => modifyEnv fun env =>
    views.addEntry (addDocumentEntry env entry) (`exposed ++ name, {kind := "exposed", tex := ""})
}

/-- Include a checked existing declaration at this point in a curated document. -/
syntax (name := renderCommand) "#render " ident (" as " str)? : command

private def renderEntry (id : Ident) (title : Option (TSyntax `str))
    (group : Option (String × String × String) := none) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo name
  unless (isStructure (← getEnv) name) || (ci matches .defnInfo _ | .thmInfo _) do
    throwErrorAt id "#render expects a definition, structure, or theorem"
  let sectionInfo := (← liftCoreM sectionHeading).getD (heading.getState (← getEnv))
  let entry := { captureEntry (← getEnv) name
    (title.map (·.getString) |>.getD ((texDecl.getParam? (← getEnv) name).map (·.title) |>.getD name.getString!))
    sectionInfo.1 sectionInfo.2 with group := group }
  modifyEnv fun env => views.addEntry
    (curatedDocument.addEntry (addDocumentEntry env entry) true)
    (`exposed ++ name, {kind := "exposed", tex := ""})

@[command_elab renderCommand]
def elabRenderCommand : CommandElab := fun stx => do
  let `(#render $id:ident $[as $title:str]?) := stx | throwUnsupportedSyntax
  renderEntry id title

/-- Related checked declarations share one editorial heading, never a
mathematical equivalence or a new declaration identity. -/
syntax (name := renderGroupCommand) "#render_group " "[" ident,+ "]" " as " str (ppSpace &"note" ppSpace str)? : command

@[command_elab renderGroupCommand]
def elabRenderGroupCommand : CommandElab := fun stx => do
  let `(#render_group [$ids:ident,*] as $title:str $[note $remark:str]?) := stx
    | throwUnsupportedSyntax
  let ids := ids.getElems
  if ids.size < 2 then throwError "#render_group expects at least two declarations"
  let groupId := (← getEnv).mainModule.toString ++ ":" ++ toString (localEntries.getState (← getEnv)).size
  let mut names : Array Name := #[]
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    if names.contains name then throwErrorAt id "Repeated declaration in #render_group"
    names := names.push name
  for id in ids do
    renderEntry id none (some (groupId, title.getString, remark.map (·.getString) |>.getD ""))

/-- An authored remark in the document stream, not a mathematical declaration. -/
elab "#render_note " text:str : command => do
  let sectionInfo := (← liftCoreM sectionHeading).getD (heading.getState (← getEnv))
  let remark : DocumentNote := { text := text.getString, sectionTitle := sectionInfo.1 }
  modifyEnv fun env => curatedDocument.addEntry
    (localDocumentItems.addEntry (documentItems.addEntry env (.inr remark)) (.inr remark)) true

/-- Shared document-wide presentation state. Scoped rules and printer callbacks
still come from each selection's snapshot. A batch host can apply later global
declaration annotations without making an incremental selection time-dependent. -/
structure DocumentPresentationContext where
  attributes : AttributeSnapshot
  globalViews : NameMap View

def captureDocumentPresentationContext (env : Environment) : DocumentPresentationContext := {
  attributes := captureDocumentAttributes env
  globalViews := views.getState env
}

/-- Compile exactly the supplied checked selections in the current elaboration
environment. Vocabulary controls which otherwise unannotated names are exposed
symbolically; emitting a declaration never implicitly changes that vocabulary.
Each entry retains its captured notation scope. When provided, `context` supplies
document-wide global annotations and views independently of the selection. -/
def prettySelectedDocument (title : String) (selection : Array Entry)
    (vocabulary : Array Name := #[])
    (context : Option DocumentPresentationContext := none) : TermElabM Json := do
  let available := entries.getState (← getEnv)
  let mut groupIds : Array String := #[]
  for entry in selection do
    if let some (id, _, _) := entry.group then
      if !groupIds.contains id then groupIds := groupIds.push id
  let completeGroups := groupIds.filter fun id => Id.run do
    let expected := available.filter (fun entry => entry.group.any (·.1 == id))
    let selected := selection.filter (fun entry => entry.group.any (·.1 == id))
    if expected.size < 2 || selected.map (·.name) != expected.map (·.name) then
      return false
    let some first := selection.findIdx? (fun entry => entry.group.any (·.1 == id))
      | return false
    return (selection.extract first (first + expected.size)).map (·.name) ==
      expected.map (·.name)
  let declarations ← selection.mapM fun entry => do
    let base := Meta.instanceExtension.modifyState (← getEnv) fun _ => entry.instanceSnapshot
    let base ← profilePrinterM "LeanPrint.restorePrinters" (← getOptions) <|
      restorePrinterSnapshot base entry.printerSnapshot
    let base ← profilePrinterM "LeanPrint.restoreProfile" (← getOptions) <|
      restoreProfileSnapshot base entry.profileSnapshot
    let base := match context with
      | some context => capturedAttributes.modifyState base fun _ => some context.attributes
      | none => base
    let activeViews := context.map (·.globalViews) |>.getD entry.viewsState
    let exposed := vocabulary.foldl (fun env name =>
      views.addEntry env (`exposed ++ name, {kind := "exposed", tex := ""}))
      (views.modifyState base fun _ => activeViews)
    let env := presentationOverrides.modifyState exposed (fun _ => entry.overrides)
    let env := schemaFieldNames.modifyState env (fun _ => entry.fieldNames)
    let j ← withEnv (notationRules.modifyState env (fun _ => entry.notations)) <|
      withOptions (·.setBool `LeanTeX.navigation true) <| withCurrHeartbeats <|
        ((declaration entry.name).run {familySubscripts := false, allowShadowing := false}).run' {}
    let j := j.setObjVal! "title" (str entry.title) |>.setObjVal! "section" (str entry.sectionTitle) |>.setObjVal! "newPage" (toJson entry.newPage)
    let j := match entry.group with
      | none => j
      | some (id, title, note) => if completeGroups.contains id then
          j.setObjVal! "group" (obj [
            ("id", str id), ("title", str title), ("note", str note)])
        else j
    let localSource := (authoredSpans.getState (← getEnv)).findSome? fun source =>
      if source.declarationName == entry.name then some source else none
    let j := if let some source := localSource then
      j.setObjVal! "sourceSpan" (sourceSpanJson source)
        |>.setObjVal! "sourceOwner" (sourceOwnerJson source)
    else j
    let owner := declarationOwnerJson (← getEnv) entry.name
    return if localSource.isSome then j else
      match owner with
      | some owner => j.setObjVal! "sourceOwner" owner
      | none => j
  let settings := views.getState (← getEnv)
  let glyphs := settings.toList.filterMap fun (n, v) =>
    if v.kind == "glyph" then some (n.getString!, str v.tex) else none
  let conventions := settings.toList.filterMap fun (n, v) =>
    if v.kind == "convention" then some (n.getString!, str v.tex) else none
  return obj [
    ("schema", toJson (2 : Nat)), ("mode", str "pretty"),
    ("leanVersion", str Lean.versionString), ("title", str title),
    ("preamble", str (fallbackPreamble ++
      ((settings.find? `_preamble).map (·.tex) |>.getD ""))),
    ("glyphs", obj glyphs), ("conventions", obj conventions),
    ("notes", toJson (#[] : Array Json)),
    ("declarations", toJson declarations)]

def prettyDocument (title : String) : CommandElabM Json := do
  if (← get).messages.hasErrors then throwError "Fix the Lean errors before exporting a document"
  let env ← getEnv
  let selection := if curatedDocument.getState env then localEntries.getState env else entries.getState env
  let items := if curatedDocument.getState env then localDocumentItems.getState env else documentItems.getState env
  let ordered := items.filterMap fun item => match item with
    | .inl entry => some entry.name
    | .inr _ => none
  unless items.isEmpty || ordered == selection.map (·.name) do
    throwError "Document order disagrees with the selection; external selectors must use LeanPrint.addDocumentEntry"
  let mut notes : Array Json := #[]
  let mut beforeDeclaration := 0
  for item in items do
    match item with
    | .inl _ => beforeDeclaration := beforeDeclaration + 1
    | .inr note => notes := notes.push (obj [
        ("beforeDeclaration", toJson beforeDeclaration),
        ("text", str note.text), ("section", str note.sectionTitle)])
  -- A batch document explicitly presents its whole inventory as vocabulary,
  -- including names selected after an earlier entry captured its own scope.
  let context := captureDocumentPresentationContext env
  let output ← liftTermElabM <| prettySelectedDocument title selection
    (selection.map (·.name)) (some context)
  return output.setObjVal! "notes" (toJson notes)

def exportPretty (path title : String) : CommandElabM Unit := do
  let output ← prettyDocument title
  liftIO <| IO.FS.writeFile path (output.pretty ++ "\n")

/-- Source-based reference data, independent of support for pretty expressions.
The original names, fields, modifiers, bodies and proofs remain available. -/
def referenceEntry (entry : SourceEntry) : MetaM Json := do
  let env ← getEnv
  let mut preview := entry.writtenAs
  let mut fields : Array Json := #[]
  let mut signature := ""
  let mut description := entry.doc
  let mut hasSorry := false
  if let some ci := env.find? entry.name then
    signature := (← ppExpr ci.type).pretty
    hasSorry := match ci with
      | .thmInfo info => info.value.hasSorry
      | .defnInfo info => info.value.hasSorry
      | _ => false
    description := (← findDocString? env entry.name).getD description
    preview ← annotationPreview entry.name
    if let some si := getStructureInfo? env entry.name then
      fields ← si.fieldNames.mapM fun field => do
        let n := (getFieldInfo? env entry.name field).map (·.projFn) |>.getD (entry.name ++ field)
        return obj [("name", str n.toString), ("doc", str (← doc n)),
          ("writtenAs", str (← annotationPreview n))]
  return obj [("name", str (privateToUserName entry.name).toString), ("kind", str entry.kind),
    ("label", str entry.label),
    ("source", str entry.source), ("sourceSpan", sourceSpanJson entry),
    ("sourceOwner", sourceOwnerJson entry),
    ("line", toJson entry.line), ("endLine", toJson entry.endLine),
    ("doc", str description), ("writtenAs", str preview), ("leanType", str signature),
    ("hasSorry", toJson hasSorry),
    ("fields", toJson fields)]

def referenceDocument (title : String) : CommandElabM Json := do
  if (← get).messages.hasErrors then throwError "Fix the Lean errors before exporting a document"
  let selection := (sourceEntries.getState (← getEnv)).qsort (fun a b => a.offset < b.offset)
  let declarations ← liftTermElabM <| selection.mapM fun entry => referenceEntry entry
  let htmlMacros := (views.getState (← getEnv)).toList.filterMap fun (n, v) =>
    if v.kind == "htmlMacro" then some (n.getString!, str v.tex) else none
  return obj [
    ("schema", toJson (1 : Nat)), ("mode", str "reference"),
    ("leanVersion", str Lean.versionString), ("title", str title),
    ("htmlMacros", obj htmlMacros),
    ("source", str (← getFileMap).source), ("declarations", toJson declarations)]

def exportReference (path title : String) : CommandElabM Unit := do
  let output ← referenceDocument title
  liftIO <| IO.FS.writeFile path (output.pretty ++ "\n")

elab "#export_document " &"pretty" path:str &"title" headingText:str : command =>
  exportPretty path.getString headingText.getString

elab "#export_document " &"reference" path:str &"title" headingText:str : command =>
  exportReference path.getString headingText.getString

-- The unqualified command is deliberately literal by default.
elab "#export_document " path:str &"title" headingText:str : command =>
  exportReference path.getString headingText.getString
end LeanPrint
