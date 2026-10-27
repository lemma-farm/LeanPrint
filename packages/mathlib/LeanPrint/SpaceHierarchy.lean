import LeanPrint.Mathematics

/-! Read compatible analytic structures as spaces, rather than an implementation
list of typeclasses. The original telescope remains in the semantic export. -/
open Lean Meta LeanTeX
namespace LeanPrint.SpaceHierarchy

private def textOf (e : Expr) : LatexPrinterM Tex := return (← latexPP e).render.1

/-- Indefinite articles for the controlled mathematical noun phrases below.
Scalar adjectives such as “real” and “complex” belong to the whole phrase. -/
private def indefinitePhrase (phrase : String) : String :=
  (if phrase == "inner product space" then "an " else "a ") ++ phrase

@[latex_pp_app any] def measurableOrUniform : LatexAppPrinter := fun f args _ => do
  let name := f.constName?.getD .anonymous
  unless [``MeasurableSpace, ``UniformSpace, ``NormedField].contains name && args.size == 1 do failure
  let x ← textOf args[0]!
  return (LatexData.ofText (x ++ (if name == ``MeasurableSpace then
    "\\text{ is a measurable space}" else if name == ``NormedField then
    "\\text{ carries a normed field structure}" else "\\text{ carries a uniformity}")) 0 (.NonAssoc 0) (.NonAssoc 0))

private def extraStructure (x : Expr) : LatexPrinterM Tex := do
  let ty ← inferType x
  let args := ty.getAppArgs
  if ty.getAppFn.isConstOf ``NormedSpace then
    return (← textOf x) ++ "\\in " ++ (← textOf ty)
  if ty.getAppFn.isConstOf ``UniformSpace && args.size == 1 then
    return (← textOf x) ++ "\\text{ a uniformity on }" ++ (← textOf args[0]!)
  if ty.getAppFn.isConstOf ``CompleteSpace && args.size == 2 then
    return (← textOf args[0]!) ++ "\\text{ complete for }" ++ (← textOf args[1]!)
  return ← textOf ty

private def project (name : Name) (args : Array Expr) : MetaM Expr :=
  mkAppOptM name (args.map some)

print_convention "\\operatorname{NormedActions}" :=
  "For the displayed scalar field K and the fixed seminormed additive group E, NormedActions_K(E) is the collection of scalar actions satisfying the vector-space axioms and the bound $\\lVert a\\mathbin{\\cdot}x\\rVert\\le\\lVert a\\rVert\\lVert x\\rVert$. A named structure and its inherited action have that name in notation subscripts. The additive group and norm stay fixed; two structure names need not denote distinct actions or different numerical invariants. OpNorm(V) denotes the operator norm on the displayed space V of bounded linear maps; quot(E;S) denotes the algebraic quotient operation on E indexed by submodules from the displayed family S; the divisor itself remains explicit in E/P."

/-- A structure value is not an element of its carrier. Ordinary implicit
instances are described by the telescope grouping below, while explicit values
are members of this collection of actual compatible scalar actions. -/
@[latex_pp_app any] def compatibleActionType : LatexAppPrinter := fun f raw _ => do
  guard (f.isConstOf ``NormedSpace && raw.size == 4)
  return LeanPrint.atomTex tex!"\\operatorname\{NormedActions}_\{{← textOf raw[0]!}}({← textOf raw[1]!})"

/-- Only inherited structure projections are abbreviated by the original
compatible action. General subrecords and arbitrary module values do not pass
this test. The dictionary reference is attached by the core printer. -/
@[latex_pp dictionary] def compatibleActionDictionary : LatexPrinter := fun e => do
  let root ← LeanPrint.parentReceiver e
  if root.isFVar then
    let ty ← inferType root
    guard (ty.getAppFn.isConstOf ``NormedSpace)
    return ← latexPP root
  if e.getAppFn.isConstOf ``ContinuousLinearMap.hasOpNorm then
    let ty ← inferType e
    guard (ty.getAppFn.isConstOf ``Norm && ty.getAppArgs.size == 1)
    return LeanPrint.atomTex tex!"\\operatorname\{OpNorm}({← textOf ty.getAppArgs[0]!})"
  if e.getAppFn.isConstOf ``Submodule.hasQuotient then
    let ty ← inferType e
    guard (ty.getAppFn.isConstOf ``HasQuotient && ty.getAppArgs.size == 2)
    return LeanPrint.atomTex tex!"\\operatorname\{quot}({← textOf ty.getAppArgs[0]!};{← textOf ty.getAppArgs[1]!})"
  failure

/-- Direct scalar application uses the same named compatible action as its
inherited module. Partial applications keep the ordinary safe fallback. -/
@[latex_pp_app any] def compatibleActionSmul : LatexAppPrinter := fun f raw _ => do
  guard (f.isConstOf ``SMul.smul && raw.size == 5)
  let root ← LeanPrint.parentReceiver raw[2]!
  guard (root.isFVar && (← inferType root).getAppFn.isConstOf ``NormedSpace)
  return (← latexPP raw[3]!).protectRight 70 ++ LatexData.nonAssocOp "\\mathbin{\\cdot}" 70 ++
    (← latexPP raw[4]!).protectLeft 70

/-- Algebraic quotient notation retains the actual submodule, and native
dictionary qualification retains the compatible scalar action used by it. -/
@[latex_pp_app any] def compatibleActionQuotient : LatexAppPrinter := fun f raw ks => do
  let args ← LeanPrint.explicitArgs raw ks
  if f.isConstOf ``Submodule.Quotient.mk then
    guard (raw.size == 7)
    let #[x] := args | failure
    return LeanPrint.atomTex tex!"[{← textOf x}]_\{{← textOf raw[5]!}}"
  if f.isConstOf ``HasQuotient.Quotient then
    guard (raw.size == 4 && raw[2]!.getAppFn.isConstOf ``Submodule.hasQuotient)
    return LeanPrint.atomTex tex!"{← textOf raw[0]!}/{← textOf raw[3]!}"
  failure

/-- Predicate voice is reserved for a structural premise. `NormedSpace` is
also the compatibility class for seminormed spaces, so separation is checked
against the actual group structure before describing a normed space. -/
def vectorSpacePredicate : LatexAppPrinter := fun f args _ => do
  let name := f.constName?.getD .anonymous
  unless [``NormedSpace, ``InnerProductSpace].contains name && args.size == 4 do failure
  let carrier := args[1]!
  let group? ← try
      pure (some (← synthInstance (← mkAppM ``NormedAddCommGroup #[carrier])))
    catch _ => pure none
  let separated ← match group? with
    | none => pure false
    | some group => do
      let parent ← project ``NormedAddCommGroup.toSeminormedAddCommGroup #[carrier, group]
      isDefEq args[3]! parent
  let adjective := if name == ``NormedSpace then
      (if separated then "normed vector space" else "seminormed vector space")
    else if separated then "inner product space" else "space with a positive semidefinite inner product"
  return (LatexData.ofText ((← textOf carrier) ++ "\\text{ is " ++ indefinitePhrase adjective ++
    " over }" ++ (← textOf args[0]!)) 0 (.NonAssoc 0) (.NonAssoc 0))

/-- A raw class type denotes compatible structure values. Its use as a hidden
ambient premise is certified separately by the binder-group callback. -/
@[latex_pp_app any] def vectorSpaceClass : LatexAppPrinter := fun f args ks => do
  if f.isConstOf ``NormedSpace then return ← compatibleActionType f args ks
  vectorSpacePredicate f args ks

private def seminormedUniform (carrier group : Expr) : MetaM Expr := do
  let pseudo ← project ``SeminormedAddCommGroup.toPseudoMetricSpace #[carrier, group]
  project ``PseudoMetricSpace.toUniformSpace #[carrier, pseudo]

private structure Space where
  carrier : Expr
  scalar : Option Expr
  description : String
  consumed : Array Nat
  deriving Inhabited

/-- Only absorb a parent structure when it is the actual one used by the
stronger class. In particular, completeness for a different uniformity cannot
turn the displayed normed space into a Banach space. Seminormed structures do
not imply separation, even when complete. -/
private def describe (bound : Array (Expr × Bool)) (carrierIndex : Nat) :
    LatexPrinterM (Option Space) := do
  let carrier := bound[carrierIndex]!.1
  let mut groupIndex := none
  let mut separated := false
  for name in [``NormedAddCommGroup, ``SeminormedAddCommGroup] do
    for i in [:bound.size] do
      unless (← bound[i]!.1.fvarId!.getDecl).binderInfo.isInstImplicit do continue
      let ty ← inferType bound[i]!.1
      if ty.getAppFn.isConstOf name && ty.getAppArgs[0]? == some carrier then
        groupIndex := some i
        separated := name == ``NormedAddCommGroup
        break
    if groupIndex.isSome then break
  let some gi := groupIndex | return none
  let group := bound[gi]!.1
  let seminorm ← if separated then
      project ``NormedAddCommGroup.toSeminormedAddCommGroup #[carrier, group]
    else pure group
  let mut vectorIndex := none
  let mut inner := false
  let mut normedChoices := 0
  for (x, _) in bound do
    let ty ← inferType x
    let args := ty.getAppArgs
    if ty.getAppFn.isConstOf ``NormedSpace && args.size == 4 && args[1]! == carrier then
      if ← isDefEq args[3]! seminorm then normedChoices := normedChoices + 1
  -- Prefer a separated inner-product structure. An independently supplied
  -- scalar action, seminorm or scalar-field structure remains explicit.
  for name in [``InnerProductSpace, ``NormedSpace] do
    if normedChoices > 1 then continue
    if name == ``InnerProductSpace && !separated then continue
    for i in [:bound.size] do
      unless (← bound[i]!.1.fvarId!.getDecl).binderInfo.isInstImplicit do continue
      let ty ← inferType bound[i]!.1
      let args := ty.getAppArgs
      if ty.getAppFn.isConstOf name && args.size == 4 && args[1]! == carrier then
        unless ← isDefEq args[3]! seminorm do continue
        if args[0]!.isConstOf ``Real || args[0]!.isConstOf ``Complex then
          let canonical ← withLCtx (← getLCtx) #[] <| synthInstance (← inferType args[2]!)
          unless ← isDefEq canonical args[2]! do continue
        vectorIndex := some i
        inner := name == ``InnerProductSpace
        break
    if vectorIndex.isSome then break
  let mut consumed := #[carrierIndex, gi]
  let mut scalar := none
  if let some vi := vectorIndex then
    consumed := consumed.push vi
    let vector := bound[vi]!.1
    let args := (← inferType vector).getAppArgs
    scalar := some args[0]!
    if inner then
      let normed ← project ``InnerProductSpace.toNormedSpace (args.push vector)
      for i in [:bound.size] do
        unless consumed.contains i do
          let x := bound[i]!.1
          if (← inferType x).getAppFn.isConstOf ``NormedSpace then
            if ← isDefEq (← inferType x) (← inferType normed) then
              if ← isDefEq x normed then consumed := consumed.push i
  let uniform ← seminormedUniform carrier seminorm
  let mut complete := false
  for i in [:bound.size] do
    let ty ← inferType bound[i]!.1
    let args := ty.getAppArgs
    if ty.getAppFn.isConstOf ``CompleteSpace && args.size == 2 && args[0]! == carrier then
      if ← isDefEq args[1]! uniform then
        consumed := consumed.push i
        complete := true
  let description := if scalar.isNone then
      (if complete then "complete " else "") ++
      (if separated then "normed additive group" else "seminormed additive group")
    else if inner then (if complete then "Hilbert space" else "inner product space")
    else if !separated then
      (if complete then "complete " else "") ++ "seminormed vector space"
    else if complete then "Banach space" else "normed vector space"
  return some { carrier, scalar, consumed, description }

private def spaceText (spaces : Array Space) : LatexPrinterM Tex := do
  let first := spaces[0]!
  let names ← spaces.mapM fun s => textOf s.carrier
  let (scalar, suffix) ← match first.scalar with
    | none => pure ("", ("" : Tex))
    | some scalar =>
      if scalar.isConstOf ``Real then pure ("real ", ("" : Tex))
      else if scalar.isConstOf ``Complex then pure ("complex ", ("" : Tex))
      else pure ("", "\\text{ over }" ++ (← textOf scalar))
  return Tex.intercalate "," names ++ "\\text{ " ++
    (if spaces.size == 1 then indefinitePhrase (scalar ++ first.description)
      else scalar ++ first.description) ++
    (if spaces.size == 1 then "}" else "s}") ++ suffix

/-- Independent ordinary binders may separate a space carrier from its compatible
instances. A value that depends on an earlier member of the space blocks the
group, so its binder scope is never moved across that member. -/
private def groupsWithIntroductions (bound : Array (Expr × Bool)) :
    LatexPrinterM (Array (BinderGroupPresentation × Array FVarId)) := do
  let mut result := #[]
  let mut start := 0
  while start < bound.size do
    unless (← inferType bound[start]!.1).isSort do
      start := start + 1
      continue
    let mut stop := start
    while stop < bound.size do
      let x := bound[stop]!.1
      unless (← inferType x).isSort || (← x.fvarId!.getDecl).binderInfo.isInstImplicit do break
      stop := stop + 1
    let contiguousStop := stop
    -- Include independent value binders only when a later instance completes
    -- the group. Proof assumptions delimit this search.
    let mut probe := stop
    while probe < bound.size do
      let x := bound[probe]!.1
      let instanceBinder := (← x.fvarId!.getDecl).binderInfo.isInstImplicit
      if (← isProof x) && !instanceBinder then break
      if instanceBinder then stop := probe + 1
      probe := probe + 1
    let mut block := bound.extract start stop
    let mut spaces : Array Space := #[]
    for i in [:block.size] do
      if (← inferType block[i]!.1).isSort then
        if let some space ← describe block i then spaces := spaces.push space
    let consumed := spaces.flatMap (·.consumed)
    let mut dependentGap := false
    for i in [contiguousStop - start:block.size] do
      let x := block[i]!.1
      unless (← x.fvarId!.getDecl).binderInfo.isInstImplicit do
        let ty ← inferType x
        for member in [:i] do
          let prior := block[member]!.1
          let instanceBinder := (← prior.fvarId!.getDecl).binderInfo.isInstImplicit
          if (consumed.contains member || instanceBinder) &&
              ty.containsFVar prior.fvarId! then
            dependentGap := true
    if dependentGap then
      stop := contiguousStop
      block := bound.extract start stop
      spaces := #[]
      for i in [:block.size] do
        if (← inferType block[i]!.1).isSort then
          if let some space ← describe block i then spaces := spaces.push space
    unless spaces.isEmpty do
      let consumed := spaces.flatMap (·.consumed)
      let mut pieces : Array Tex := #[]
      let mut introduced : Array FVarId := #[]
      -- Scalar fields and unrelated carriers are introduced before spaces that
      -- may depend on them; no hypothesis or ordinary value binder is crossed.
      for i in [:block.size] do
        unless consumed.contains i do
          let x := block[i]!.1
          unless (← x.fvarId!.getDecl).binderInfo.isInstImplicit do
            pieces := pieces.push (← renderBinding x)
            introduced := introduced.push x.fvarId!
      let mut done : Array Nat := #[]
      for i in [:spaces.size] do
        if done.contains i then continue
        let mut same := #[spaces[i]!]
        for j in [i + 1:spaces.size] do
          if spaces[j]!.scalar == spaces[i]!.scalar && spaces[j]!.description == spaces[i]!.description then
            same := same.push spaces[j]!
            done := done.push j
        pieces := pieces.push (← spaceText same)
        introduced := introduced ++ same.map (·.carrier.fvarId!)
      let mut extra := #[]
      for i in [:block.size] do
        unless consumed.contains i do
          let x := block[i]!.1
          if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then
            -- A named compatible action is mathematical data. Introduce it
            -- under the group's universal quantifier after its carrier,
            -- rather than placing a free name in a "satisfying" condition.
            if (← inferType x).getAppFn.isConstOf ``NormedSpace then
              pieces := pieces.push (← extraStructure x)
              introduced := introduced.push x.fvarId!
            else
              extra := extra.push (← extraStructure x)
      let suffix := if extra.isEmpty then ("" : Tex) else
        "\\text{ satisfying }\\allowbreak\\;" ++ Tex.intercalate ",\\allowbreak\\;" extra
      -- Each piece introduces an independent binder or space. Let narrow
      -- TeX and browser math rows wrap at that authored boundary.
      result := result.push ({
        start, count := stop - start
        tex := Tex.intercalate ";\\allowbreak\\;" pieces ++ suffix}, introduced)
    start := stop
  return result

/-- Compact group presentation retains its original public callback type. -/
def groups (bound : Array (Expr × Bool)) : LatexPrinterM (Array BinderGroupPresentation) := do
  return (← groupsWithIntroductions bound).map (·.1)

/-- Compose space descriptions with the mathematical bounded-binder rule.
Both dependencies are explicit declarations; no callback is captured at import. -/
@[print_binder_group 1100] def spaceBinderGroups : BinderGroupPresentationCallback := fun bound => do
  let spaces ← groups bound
  let mut result := spaces
  let mut start := 0
  for group in spaces do
    let prior ← MathPresentation.boundedGroups (bound.extract start group.start)
    result := result ++ prior.map (fun g => {g with start := g.start + start})
    start := group.start + group.count
  let prior ← MathPresentation.boundedGroups (bound.extract start bound.size)
  result := result ++ prior.map (fun g => {g with start := g.start + start})
  -- The carrier may live outside this telescope (for example after a preceding
  -- hypothesis), leaving a single ambient compatibility instance ungrouped.
  -- Certify its structural-premise prose here, without changing the raw class
  -- type. The exporter bypasses such groups when a displayed operation names
  -- the actual instance value; explicit structure binders never enter here.
  for i in [:bound.size] do
    -- Keep nested alternatives even inside a larger group: if that group must
    -- expand to expose a displayed instance, its unused neighbors still need
    -- valid structural premises rather than anonymous collection-valued rows.
    if result.any (fun g => g.start == i) then continue
    let x := bound[i]!.1
    unless (← x.fvarId!.getDecl).binderInfo.isInstImplicit do continue
    let type ← inferType x
    unless type.getAppFn.isConstOf ``NormedSpace do continue
    let predicate ← vectorSpacePredicate type.getAppFn type.getAppArgs #[]
    result := result.push { start := i, count := 1, tex := predicate.render.1 }
  return result

/-- Exact owned fragment trees may differ only in occurrence counters. Local
and declaration identities, literals, source fallback and punctuation agree. -/
private def sameOwnedTex : Tex → Tex → Bool
  | .text a, .text b => a == b
  | .append a b, .append c d => sameOwnedTex a c && sameOwnedTex b d
  | .reference a x, .reference b y => a.identity == b.identity && sameOwnedTex x y
  | .fallback a x, .fallback b y => a == b && x == y
  | _, _ => false

/-- Certify the carrier and data names actually introduced by this profile's
typed group construction. Anonymous structural instances are never certified.
Slice-local reconstruction supports delegating profiles; structured equality
prevents a different same-span presentation from borrowing the certificate. -/
@[print_binder_introductions 1100] def spaceBinderIntroductions :
    BinderGroupIntroductionsCallback := fun bound group => do
  let block := bound.extract group.start (group.start + group.count)
  for (own, introduced) in ← groupsWithIntroductions block do
    if own.start == 0 && own.count == group.count && sameOwnedTex own.tex group.tex then
      return introduced
  return #[]

end LeanPrint.SpaceHierarchy
