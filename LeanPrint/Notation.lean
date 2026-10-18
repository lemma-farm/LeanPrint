import LeanPrint.Source

/-! Rendering attached to ordinary Lean notation. Lean's parser and notation
elaborator remain in charge. A second elaboration of the RHS builds a typed
pattern with holes for the notation operands; Lean unification recovers those
operands from expressions, including implicit arguments. No expression is rewritten. -/
open Lean Meta Elab Command Term LeanTeX
namespace LeanPrint

/-- Preserve explicit source annotations without changing their elaboration or
kernel meaning. Inferred types and inserted coercions carry no marker. -/
@[term_elab Lean.Parser.Term.typeAscription]
def elabPresentedType : Term.TermElab := fun stx expected => do
  let e ← Term.elabTypeAscription stx expected
  -- Mathlib macros also insert type-ascription syntax to guide elaboration.
  -- Only a canonical source range proves that the author wrote this one.
  if (stx.getRange? (canonicalOnly := true)).isNone then return e
  match stx with
  | `(($_term : $_type)) =>
    return mkMData (KVMap.empty.setBool `LeanPrint.explicitType true) e
  | _ => return e

@[term_elab coeNotation]
def elabPresentedCoe : Term.TermElab := fun stx expected => do
  let e ← Term.elabCoe stx expected
  if (stx.getRange? (canonicalOnly := true)).isSome then
    return mkMData (KVMap.empty.setBool `LeanPrint.explicitType true) e
  return e


inductive TemplatePart where
  | literal (text : String)
  | argument (index : Nat)
  deriving Inhabited, Repr

/-- Parse entire numeric placeholders, so #1 never consumes a prefix of #10. -/
partial def numberedTemplate (text : String) (arity : Nat) : Except String (Array TemplatePart) := do
  let parts ← go text.toList "" #[]
  for i in [:arity] do
    unless parts.any (fun p => match p with | .argument j => i == j | _ => false) do
      throw s!"Rendering drops notation operand #{i + 1}"
  return parts
where
  go : List Char → String → Array TemplatePart → Except String (Array TemplatePart)
    | [], acc, parts => return parts.push (.literal acc)
    | '#' :: c :: cs, acc, parts => do
      if c.isDigit then
        let digits := (c :: cs).takeWhile Char.isDigit
        let some n := (String.ofList digits).toNat? | throw "Invalid operand number"
        if n == 0 || n > arity then throw s!"Unknown notation operand #{n}"
        go ((c :: cs).drop digits.length) "" (parts.push (.literal acc) |>.push (.argument (n - 1)))
      else go (c :: cs) (acc.push '#') parts
    | c :: cs, acc, parts => go cs (acc.push c) parts

structure NotationRule where
  kind : Name
  priority : Nat := 1000
  parts : Array TemplatePart
  pattern : Expr
  levels : Array Name
  numVars : Nat
  operands : Array Nat
  deriving Inhabited

initialize notationRules : SimpleScopedEnvExtension NotationRule (Array NotationRule) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    -- Descending priority; the newly active rule wins ties. Keep ordering in
    -- the scoped state, so rendering does not sort on every expression.
    addEntry := fun rules rule =>
      let i := (rules.findIdx? (fun old => old.priority ≤ rule.priority)).getD rules.size
      rules.extract 0 i ++ #[rule] ++ rules.extract i rules.size
  }

/-- A rule with the same constant head matches its typed arguments, not an
unfolding of the operator's implementation. In particular, a rejected coercion
to a type must not unfold an integral or differential operator to compare it.
Normal definitional equality still accepts ordinary type synonyms in operands. -/
def matchNotation (pattern actual : Expr) : MetaM Bool := withTransparency .default do
  if let .const pn pl := pattern.getAppFn then
    if let .const an al := actual.getAppFn then
      let ps := pattern.getAppArgs
      let args := actual.getAppArgs
      unless pn == an && pl.length == al.length && ps.size == args.size do return false
      for p in pl, a in al do
        unless ← isLevelDefEq p a do return false
      for p in ps, a in args do
        unless ← isDefEq p a do return false
      return true
  isDefEq pattern actual

/-- Higher priority wins; most recently activated wins ties. Failed matches
continue to lower-priority rules, in an isolated metavariable state. -/
private def matchingNotationArguments? (rule : NotationRule) (e : Expr) :
    LatexPrinterM (Option (Array Expr)) := do
  withMCtx (← getMCtx) do
    let levels ← rule.levels.mapM fun _ => mkFreshLevelMVar
    let pattern := rule.pattern.instantiateLevelParamsArray rule.levels levels
    let (vars, _, body) ← lambdaMetaTelescope pattern (some rule.numVars)
    unless ← matchNotation body e do return none
    let mut args := #[]
    for i in rule.operands do
      let arg ← instantiateMVars vars[i]!
      if arg.hasMVar then return none
      args := args.push arg
    return some args

/-- Test whether an active notation actually matches this elaborated expression.
A shared syntax kind alone does not establish ownership of an unrelated term. -/
def hasMatchingNotation (e : Expr) : LatexPrinterM Bool := do
  for rule in notationRules.getState (← getEnv) do
    if rule.kind != LeanTeX.getExprKind e then continue
    if (← matchingNotationArguments? rule e).isSome then return true
  return false

def nativeNotationPrinter : LatexPrinter := fun e => do
  for rule in notationRules.getState (← getEnv) do
    if rule.kind != LeanTeX.getExprKind e then continue
    if let some operands ← matchingNotationArguments? rule e then
      let args ← operands.mapM latexPP
      let mut tex : Tex := .text ""
      for k in [:rule.parts.size] do
        match rule.parts[k]! with
        | .literal s => tex := tex ++ s
        | .argument i =>
          -- Only a whole, directly enclosed operand is already protected.
          -- For example f(#1) and \sqrt{#1}; not (#1 + #2) or #1^2.
          let before := if k > 0 then rule.parts[k - 1]! else .literal ""
          let after := rule.parts[k + 1]?.getD (.literal "")
          let enclosed := match before, after with
            | .literal l, .literal r =>
              (l.endsWith "(" && r.startsWith ")") ||
              (l.endsWith "[" && r.startsWith "]") ||
              (l.endsWith "{" && r.startsWith "}")
            | _, _ => false
          tex := tex ++ (if enclosed then args[i]!.render.1 else args[i]!.toAtom.render.1)
      return atom tex
  failure

syntax (name := renders_as) "renders_as " str (" (" &"priority" " := " num ")")? : attr
syntax (name := renders_transparently) "renders_transparently" : attr

/-- The annotation uses Lean's normal notation parser. Other attributes and
all notation options are forwarded to Lean's own elaborator unchanged. -/
@[command_elab Lean.Parser.Command.notation] def elabRenderedNotation : CommandElab
  | stx@`($[$doc?:docComment]? $[@[$attrs?,*]]? $attrKind:attrKind
      notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $rhs) => do
    let attrs := attrs?.map (·.getElems) |>.getD #[]
    let mut format : Option String := none
    let mut transparent := false
    let mut renderPriority := 1000
    let mut rest : TSyntaxArray ``Parser.Term.attrInstance := #[]
    for attr in attrs do
      match attr with
      | `(Parser.Term.attrInstance| renders_transparently) =>
        if transparent then throwError "Duplicate renders_transparently annotation"
        transparent := true
      | `(Parser.Term.attrInstance| renders_as $value:str $[(priority := $priority:num)]?) =>
        if format.isSome then throwError "Duplicate renders_as annotation"
        format := some value.getString
        renderPriority := priority.map (·.getNat) |>.getD 1000
      | _ => rest := rest.push ⟨attr⟩
    if transparent && format.isSome then
      throwError "renders_transparently cannot be combined with renders_as"
    let original ← `($[$doc?:docComment]? @[$rest,*] $attrKind:attrKind
      notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $rhs)
    let label := String.intercalate " " <| items.toList.map fun item =>
      if item.raw.getKind == ``Parser.Command.identPrec then item.raw[0].getId.simpMacroScopes.toString
      else item.raw.isStrLit?.getD (item.raw.reprint.getD "")
    let some template := format | do
      Lean.Elab.Command.elabNotation (if transparent then original else stx)
      captureSource (stx.setArg 0 mkNullNode) "notation" .anonymous
        (doc?.map (·.getDocString) |>.getD "") "" label
        (rendersTransparently := transparent)
      return
    let vars := items.filterMap fun item =>
      if item.raw.getKind == ``Parser.Command.identPrec then some item.raw[0].getId else none
    let parts ← match numberedTemplate template vars.size with
      | .ok parts => pure parts
      | .error message => throwErrorAt stx message
    let compileRule (asType : Bool) := liftTermElabM <| withoutModifyingStateWithInfoAndMessages do
      -- Inspect native macro expansions too: an operand may occur in function
      -- position only inside another notation. The original RHS still goes to
      -- Lean's notation elaborator below, preserving its macro information.
      let expanded ← liftMacroM <| expandMacros rhs.raw
      let holeNames := vars.mapIdx fun i _ => Name.mkSimple s!"_leanprintOperand{i}"
      let operandExprs ← holeNames.mapIdxM fun i name => do
        -- Lean needs a function-shaped expected type for a hole used in
        -- function position. Derive only its arity from native application
        -- syntax; argument/result types are still inferred by Lean.
        let mut arity := 0
        for node in expanded.topDown do
          if node.isOfKind ``Parser.Term.app && node[0].isIdent && node[0].getId == vars[i]! then
            arity := max arity node[1].getArgs.size
        let mut type ← mkFreshTypeMVar
        for _ in [:arity] do type ← mkArrow (← mkFreshTypeMVar) type
        mkFreshExprMVar type .natural name
      -- Create operands outside the RHS's binders. A named hole elaborated
      -- inside a lambda would incorrectly be allowed to depend on that lambda's
      -- bound variable. Reused-expression syntax preserves these identities.
      let holes ← operandExprs.mapM exprToSyntax
      let patternSyntax := expanded.rewriteBottomUp fun node =>
        if node.isIdent then (vars.findIdx? (· == node.getId)).map (holes[·]!.raw) |>.getD node
        else node
      withTheReader Term.Context ({ · with ignoreTCFailures := true, errToSorry := false }) <|
        withSynthesizeLight do
          let pattern ← if asType then elabType patternSyntax else elabTerm patternSyntax none
          synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
          let pattern ← instantiateMVars pattern
          let kind := LeanTeX.getExprKind pattern
          if pattern.getAppFn.isMVar then throwError "Notation must have a fixed expression head"
          let abstracted ← abstractMVars pattern
          if abstracted.expr.hasFVar then
            throwError "Rendering a notation with captured section variables is unsupported; make them notation operands"
          let operands ← operandExprs.mapIdxM fun j operand => do
            let operand ← instantiateMVars operand
            let some i := abstracted.mvars.findIdx? (· == operand)
              | throwError "Cannot recover notation operand {vars[j]!}; it must occur in the elaborated right-hand side"
            return i
          return {
            kind := kind
            priority := renderPriority
            parts := parts
            pattern := abstracted.expr
            levels := abstracted.paramNames
            numVars := abstracted.numMVars
            operands := operands
            : NotationRule
          }
    let rule ← compileRule false
    -- A notation can denote an object that Lean coerces to a type. Ask Lean to
    -- derive that pattern too; never hard-code the object's coercion or carrier.
    let asType ← try
        let typed ← compileRule true
        pure (if typed.kind == rule.kind && typed.pattern == rule.pattern then none else some typed)
      catch _ => pure none
    -- Preserve Lean's original macro, unexpander, parsing, and elaboration behavior.
    Lean.Elab.Command.elabNotation original
    let names ← vars.mapM fun n => liftCoreM (previewName n.eraseMacroScopes)
    let mut preview := ""
    for part in parts do
      preview := preview ++ (match part with
        | .literal s => s
        | .argument i => names[i]!)
    -- Capture once, even when the notation has an additional coerced type pattern.
    captureSource (stx.setArg 0 mkNullNode) "notation" .anonymous
      (doc?.map (·.getDocString) |>.getD "") preview label
    -- The hook itself is generic and global. Only the active rule set has scope.
    -- This also lets exports restore the rules captured at each declaration.
    for rule in #[rule] ++ asType.toArray do
      notationRules.add rule (← liftMacroM <| toAttributeKind attrKind)
      elabCommand (← `(attribute [latex_pp $(mkIdent rule.kind)] LeanPrint.nativeNotationPrinter))
  | _ => throwUnsupportedSyntax

end LeanPrint
