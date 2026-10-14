import LeanPrint.SpaceHierarchy
import LeanPrint.Export

open Lean Meta Elab Command
namespace SpaceHierarchyTests

def fourSpaces (D E F G : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : Prop := True

-- Independent scalar data separates carriers from their compatible instances.
def separatedParameters (ι κ E F G : Type) (h : κ → ℝ) (q : ι → κ → ℝ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : Prop := True

def dependentGap (E : Type) (x : E) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop := True

def complexBanach (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : Prop := True

def realBanach (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Prop := True

def complexHilbert (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Prop := True

def hilbert (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Prop := True

def innerProduct (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Prop := True

def mixed (D E : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [MeasurableSpace D] : Prop := True

-- Completeness belongs to a different uniform structure, so E is not declared Banach.
def differentUniformity (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [u : UniformSpace E] [@CompleteSpace E u] : Prop := True

-- A seminormed group must never become a normed vector space just because
-- Mathlib calls the scalar compatibility class `NormedSpace`.
def seminormed (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop := True

def completeSeminormed (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Prop := True

def additive (D E : Type) [NormedAddCommGroup D] [NormedAddCommGroup E] : Prop := True

def completeAdditive (E : Type) [NormedAddCommGroup E] [CompleteSpace E] : Prop := True

def semiAdditive (E : Type) [SeminormedAddCommGroup E] : Prop := True

-- The scalar action uses a separate seminorm, not the separated group instance.
set_option linter.overlappingInstances false in
def separateSeminorm (E : Type) [NormedAddCommGroup E] [s : SeminormedAddCommGroup E]
    [@NormedSpace ℝ E _ s] : Prop := True

def semiDifferentUniformity (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [u : UniformSpace E] [@CompleteSpace E u] : Prop := True

set_option linter.overlappingInstances false in
def independentAction (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedSpace ℝ E] : Prop := True

def noncanonicalScalar (E : Type) [NormedField ℝ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Prop := True

def boundedAfter (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (_h : 0 < n) : Prop := True

structure Operator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  apply : E → E

private def grouping (n : Name) : TermElabM String := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs _ => do
    let (groups, _) ← ((LeanPrint.SpaceHierarchy.groups (xs.map (·, true))).run {}).run {}
    return String.intercalate " | " (groups.toList.map (·.tex))

elab "#check_space_hierarchy" : command => liftTermElabM do
  let check (n : Name) (required forbidden : List String) := do
    let actual ← grouping n
    for s in required do
      unless (actual.splitOn s).length > 1 do throwError "Missing {s} in {n}: {actual}"
    for s in forbidden do
      if (actual.splitOn s).length > 1 then throwError "Unexpected {s} in {n}: {actual}"
  check ``fourSpaces ["D,E,F,G", "real normed vector spaces"] ["additive group", "satisfying"]
  check ``separatedParameters ["E,F,G", "real normed vector spaces", "h", "q"] ["satisfying", "additive group"]
  check ``dependentGap ["E", "x"] ["real normed vector space"]
  check ``complexBanach ["complex Banach space"] ["satisfying"]
  check ``realBanach ["real Banach space"] ["satisfying"]
  check ``complexHilbert ["complex Hilbert space"] ["satisfying"]
  check ``hilbert ["real Hilbert space"] ["satisfying"]
  check ``innerProduct ["complex inner product space"] ["Hilbert", "satisfying"]
  check ``mixed ["real normed vector space", "complex Banach space", "satisfying", "measurable"] []
  check ``differentUniformity ["real normed vector space", "satisfying"] ["Banach"]
  check ``independentAction ["real inner product space", "satisfying", "is a normed"] []
  check ``seminormed ["real seminormed vector space"] ["real normed", "Banach", "Hilbert", "satisfying"]
  check ``completeSeminormed ["real complete seminormed vector space"] ["Banach", "Hilbert", "satisfying"]
  check ``additive ["D,E", "normed additive groups"] ["vector", "Banach", "satisfying"]
  check ``completeAdditive ["complete normed additive group"] ["Banach", "vector", "satisfying"]
  check ``semiAdditive ["seminormed additive group"] ["a normed", "vector", "satisfying"]
  check ``separateSeminorm ["normed additive group", "satisfying", "seminormed vector space"]
    ["real normed vector space", "Banach", "Hilbert"]
  check ``semiDifferentUniformity ["real seminormed vector space", "satisfying"]
    ["complete seminormed", "Banach", "Hilbert"]
  let (semi, _) ← ((LeanPrint.expression (← getConstInfo ``seminormed).type).run {}).run {}
  unless (semi.compress.splitOn "seminormed vector space").length > 1 do
    throwError "Unconsolidated seminormed space was mislabeled: {semi}"
  check ``noncanonicalScalar ["normed additive group", "satisfying", "normed field"]
    ["real normed vector space", "Banach", "Hilbert"]
  -- Exercise the public semantic export and shared logical view, not just the helper.
  let (j, _) ← ((LeanPrint.expression (← getConstInfo ``fourSpaces).type).run {}).run {}
  let logical := LeanPrint.Document.logicalTree j
  unless (logical.compress.splitOn "real normed vector spaces").length == 2 do
    throwError "Shared logical export did not consolidate spaces: {logical}"
  let (bounded, _) ← ((LeanPrint.expression (← getConstInfo ``boundedAfter).type).run {}).run {}
  let view := (LeanPrint.Document.logicalTree bounded).compress
  unless (view.splitOn "real normed vector space").length > 1 &&
      (view.splitOn "n > 0").length > 1 do
    throwError "Hierarchy grouping displaced later bounded quantifiers: {view}"
  for name in [``fourSpaces, ``Operator] do
    let (declaration, _) ← ((LeanPrint.declaration name).run {}).run {}
    let context := if name == ``fourSpaces then
      (declaration.getObjVal? "definition").toOption.getD Json.null else declaration
    let .ok parameters := context.getObjValAs? (Array Json) "parameters"
      | throwError "Missing declaration context: {declaration}"
    unless parameters.size == 1 do throwError "Space parameters were not consolidated: {parameters}"
    let .ok sources := parameters[0]!.getObjValAs? (Array Json) "sources"
      | throwError "Grouped parameter lost original declarations: {parameters}"
    unless sources.size == (if name == ``fourSpaces then 12 else 3) do
      throwError "Grouped parameter omitted original assumptions: {sources}"
    unless ((parameters[0]!.getObjValAs? String "bindingTex").toOption.getD "").contains ' ' do
      throwError "No mathematical space description in context: {parameters}"
  unless (j.compress.splitOn "NormedAddCommGroup").length > 1 do
    throwError "Original assumptions disappeared from semantic export"

#check_space_hierarchy
set_option LeanPrint.compact true in
#check_space_hierarchy
end SpaceHierarchyTests
