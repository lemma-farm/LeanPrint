import LeanPrint.Core.Model

/-! Pure boundary checks. Reference validation checks supplied evidence; absence
of references in a legacy payload is not evidence that it is closed. -/
namespace LeanPrint.Core
open Lean

def validateSource (source : SourceSpan) : Except String Unit := do
  unless source.startByte ≤ source.endByte do throw "Source range is reversed"
  unless source.endByte - source.startByte == source.text.utf8ByteSize do
    throw "Source range length does not equal literal UTF-8 byte length"

partial def validateFragment (fragment : MathFragment) (scope : Array BinderId := #[]) : Except String Unit :=
  match fragment with
  | .text _ => pure ()
  | .fallback tex generatedLean => do
    unless !tex.isEmpty && !generatedLean.isEmpty do throw "Empty generated fallback fragment"
  | .group children => children.forM (validateFragment · scope)
  | .reference target children => do
    unless !target.id.isEmpty && target.id.toList.all (fun c => c.isDigit || c == '_') do
      throw s!"Invalid encoded navigation identity: {target.id}"
    if let some binding := target.bindingId then
      -- A navigation target can be bound *inside* this complete formula. Only
      -- Formula.references asserts free-variable use in the surrounding scope.
      unless !binding.isEmpty do throw "Navigation binder identity is empty"
    children.forM (validateFragment · scope)

def validateFragments (tex : String) (fragments : Array MathFragment)
    (scope : Array BinderId := #[]) : Except String Unit := do
  unless fragments.isEmpty do
    unless String.join (fragments.toList.map MathFragment.plainTex) == tex do
      throw "Mathematical navigation fragments change visible TeX"
    fragments.forM (validateFragment · scope)

def validateFormula (formula : Formula) (scope : Array BinderId := #[]) : Except String Unit := do
  for reference in formula.references do
    unless scope.contains reference do throw s!"Free presentation reference: {reference}"
  if let some source := formula.source then validateSource source
  if let .literal source := formula.provenance then validateSource source
  validateFragments formula.tex formula.fragments scope
  if let some equation := formula.equation then
    unless formula.leanFallback.isNone do throw "A mixed equation cannot claim to be generated Lean text"
    unless formula.tex == equation.lhs.tex ++ " := " ++ equation.rhs.tex do
      throw "Equation parts do not match mathematical display"
    validateFragments equation.lhs.tex equation.lhs.fragments scope
    validateFragments equation.rhs.tex equation.rhs.fragments scope

/-- Check the representation actually chosen for display. Metadata-only formulas
may be empty; every selected formula and each mixed-equation operand must not be. -/
def validateFormulaPresentation (formula : Formula) : Except String Unit := do
  let check (tex : String) (fallback : Option String) : Except String Unit := do
    match fallback with
    | some generated =>
      unless !generated.trimAscii.toString.isEmpty do throw "Selected generated Lean fallback is blank"
    | none =>
      unless !tex.trimAscii.toString.isEmpty do throw "Selected mathematical formula is blank"
  if let some equation := formula.equation then
    check equation.lhs.tex equation.lhs.leanFallback
    check equation.rhs.tex equation.rhs.leanFallback
  else
    check formula.tex formula.leanFallback

/-- Empty IDs identify display-only groups, never a fresh semantic binder.
Original grouped IDs may be explicitly supplied in `sources`. -/
private def sourceIds (sources : Array Json) : Array String := sources.filterMap fun source =>
  (source.getObjValAs? String "id").toOption.filter (!·.isEmpty)

def validateBindings (bindings : Array Binding) (scope : Array BinderId := #[]) :
    Except String (Array BinderId) := do
  let mut scope := scope
  for binding in bindings do
    validateFormula binding.type scope
    if let some value := binding.value then validateFormula value scope
    -- A destructured receiver and its explicitly recorded components coexist.
    -- Repeated evidence within this binding is harmless; prior-scope collisions are not.
    let ids := ((if binding.id.isEmpty then #[] else #[binding.id]) ++ sourceIds binding.sources).foldl
      (fun ids id => if ids.contains id then ids else ids.push id) (#[] : Array String)
    for id in ids do
      if scope.contains id then throw s!"Duplicate presentation binder: {id}"
      scope := scope.push id
    validateFormula binding.display scope
  return scope

partial def validateLogical (logical : Logical) (scope : Array BinderId := #[]) : Except String Unit := do
  match logical with
  | .formula formula => validateFormula formula scope
  | .scope _ bindings body | .letBindings bindings body =>
    validateLogical body (← validateBindings bindings scope)
  | .assumption header bindings premises body =>
    unless header.kind == .assumption do throw "Structured premises require an assumption scope"
    unless bindings.size == premises.size do throw "Assumption premise/binding count mismatch"
    let mut scope := scope
    for (binding, premise) in bindings.zip premises do
      validateLogical premise scope
      scope ← validateBindings #[binding] scope
    validateLogical body scope
  | .group _ _ children =>
    for child in children do validateLogical child scope

/-- Record fields form a dependent telescope. Projection declaration names
cannot stand in for local free-variable identities. -/
def validateFields (fields : Array Field) (scope : Array BinderId) : Except String (Array BinderId) := do
  let mut scope := scope
  for field in fields do
    validateLogical field.type scope
    if let some id := field.binderId then
      if id.isEmpty || scope.contains id then throw s!"Invalid record-field binder: {id}"
      scope := scope.push id
    validateFormula field.binding scope
  return scope

def validateDeclaration (decl : Declaration) : Except String Unit := do
  unless !decl.id.isEmpty do throw "Declaration identity is empty"
  if let some owner := decl.owner then
    unless !owner.moduleName.isEmpty do throw "Recorded source owner has an empty module name"
  if decl.source.isNone then
    let reason := match decl.sourceAbsence with | .unknown reason | .unavailable reason => reason
    unless !reason.isEmpty do throw "Missing source requires an explicit availability explanation"
  let scope ← validateBindings decl.context
  validateLogical decl.body scope
  if let some definition := decl.definition then
    validateFormula definition.lhs scope
    validateLogical definition.body scope
    if let some presentation := definition.presentation then validateLogical presentation scope
    if let some resultType := definition.resultType then validateFormula resultType scope
  if let some signature := decl.signature then validateFormula signature scope
  if let some relationship := decl.relationship then
    unless decl.kind == .definition && decl.definition.isSome && decl.sourceKind == "instance" do
      throw "Projection relationships require the original instance definition"
    unless ["Coe", "CoeOut"].contains relationship.family &&
        !relationship.owner.isEmpty && !relationship.parent.isEmpty && !relationship.projection.isEmpty do
      throw "Invalid projection relationship identity"
    for formula in #[relationship.sourceType, relationship.targetType, relationship.map] do
      validateFormula formula scope
      validateFormulaPresentation formula
      -- These are expression components spliced into a larger formula. A
      -- standalone source-only fallback or equation layout cannot be spliced.
      unless !formula.tex.trimAscii.toString.isEmpty && formula.equation.isNone do
        throw "Projection relationship components require composable mathematical TeX"
  if let some source := decl.source then validateSource source
  if let some writtenAs := decl.writtenAs then validateFormula writtenAs scope
  -- Constructor fields introduce parent receivers in their original telescope.
  -- Inherited projection views can refer to those receivers but do not replace them.
  let mut fieldScope ← validateFields decl.fields scope
  for parent in decl.parents do
    validateFormula parent.type fieldScope
    if let some receiver := parent.receiver then validateFormula receiver fieldScope
    fieldScope ← validateFields parent.fields fieldScope
    if let some components := parent.components then validateFormula components fieldScope
  for field in decl.fieldPresentation do
    validateFormula field.binding fieldScope
    validateLogical field.type fieldScope

partial def validateBlock (block : Block) : Except String Unit := do
  match block with
  | .declaration decl => validateDeclaration decl
  | .paragraph _ => pure ()
  | .formula formula => validateFormula formula
  | .literal source => validateSource source
  | .editorialGroup id title _ children =>
    if id.isEmpty || title.isEmpty || children.size < 2 then
      throw "Editorial groups need an ID, title, and at least two declarations"
    for child in children do
      let .declaration decl := child
        | throw "Editorial groups contain declarations only"
      validateDeclaration decl
  | .section _ _ _ children | .inclusion _ children =>
    for child in children do validateBlock child

def validate (doc : Document) : Except String Unit :=
  doc.blocks.forM validateBlock

end LeanPrint.Core
