import LeanPrint.Mathematics
import LeanPrint.Compiler
import LeanPrint.Core.Decode

open Lean Meta Elab Command Term LeanPrint

namespace MetricTransport

noncomputable section
set_option LeanPrint.showScalarTypes false

@[tex_name "T"]
abbrev Time := Metric.Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)

def Snowflake (carrier : Type) [Dist carrier] (exponent : ℝ)
    (positive : 0 < exponent) (bounded : exponent ≤ 1) :=
  Metric.Snowflaking carrier exponent positive bounded

def UnmetrizedCopy (carrier : Type) :=
  Metric.Snowflaking carrier (1 / 2 : ℝ) (by norm_num) (by norm_num)

@[tex_name "\\iota"]
def coordinates : (ℝ × Time) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.refl ℝ).prodCongr Metric.Snowflaking.homeomorph

def swap : (ℝ × ℕ) ≃ₜ (ℕ × ℝ) := Homeomorph.prodComm ℝ ℕ

private def definitionExpression (name : Name) : TermElabM Json := do
  let info ← getConstInfoDefn name
  let (definition, _) ← ((definitionBody (mkConst name) info.value).run {}).run {}
  ofExcept <| definition.getObjVal? "body"

run_cmd liftTermElabM do
  let body ← definitionExpression ``Time
  let rendered ← ofExcept <| body.getObjValAs? String "tex"
  unless rendered.contains "d_{\\mathbb R}^{\\frac{1}{2}}" do
    throwError "The defining metric is missing: {rendered}"
  unless (body.getObjValAs? String "kind").toOption == some "app" do
    throwError "The metric view replaced the construction's expression evidence"
  let generic ← definitionExpression ``Snowflake
  let rendered ← ofExcept <| generic.getObjValAs? String "tex"
  unless rendered.contains "pointwise power" && rendered.contains "exponent" do
    throwError "The metric view depends on a specific carrier or exponent: {rendered}"
  let unmetrized ← definitionExpression ``UnmetrizedCopy
  let rendered ← ofExcept <| unmetrized.getObjValAs? String "tex"
  unless rendered.contains "Snowflake" && !rendered.contains "pointwise power" do
    throwError "Invented a metric for an unmetrized carrier: {rendered}"
  let map ← definitionExpression ``coordinates
  let rendered ← ofExcept <| map.getObjValAs? String "tex"
  unless rendered.contains "\\mathbb R \\times T" &&
      rendered.contains "\\simeq_{\\mathrm{top}}\\mathbb R \\times \\mathbb R" do
    throwError "Coordinate transport lost its source or target: {rendered}"
  let map ← definitionExpression ``swap
  let rendered ← ofExcept <| map.getObjValAs? String "tex"
  unless rendered.contains "prodComm" && rendered.contains "\\simeq" do
    throwError "A nonidentity homeomorphism lost its actual action: {rendered}"
  let nested ← elabTerm (← `(Metric.Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num))) none
  synthesizeSyntheticMVarsNoPostponing
  let rendered ← LeanTeX.run_latexPP (← instantiateMVars nested) {}
  unless rendered.contains "Snowflake" && !rendered.contains "pointwise power" do
    throwError "Defining-root detail leaked into nested notation: {rendered}"
  let compiled ← Compiler.compileDeclarations #[
    {name := ``Snowflake, occurrenceId := "metric"},
    {name := ``coordinates, occurrenceId := "coordinates"}]
  let _ ← ofExcept <| Core.decodePlan compiled.toJson

section
attribute [local tex_notation "\\mathsf{Custom}(@X@;@α@)"] Metric.Snowflaking
run_cmd liftTermElabM do
  let body ← definitionExpression ``Time
  let rendered ← ofExcept <| body.getObjValAs? String "tex"
  unless rendered.contains "Custom" && !rendered.contains "pointwise power" do
    throwError "The metric description overrode authored notation: {rendered}"
end

example (space : ℝ) (time : Time) : coordinates (space, time) = (space, time.val) := rfl

example (first second : ℝ) :
    dist (Metric.Snowflaking.toSnowflaking first : Time)
      (Metric.Snowflaking.toSnowflaking second) = |first - second| ^ (1 / 2 : ℝ) := rfl

instance : MeasurableSpace Time := borel Time
instance : BorelSpace Time := ⟨rfl⟩

open MeasureTheory in
example (dimension : ℝ) :
    Measure.map coordinates.toMeasurableEquiv
      (Measure.hausdorffMeasure (X := ℝ × Time) dimension) =
    Measure.map
      ((Homeomorph.refl ℝ).prodCongr Metric.Snowflaking.homeomorph).toMeasurableEquiv
      (Measure.hausdorffMeasure (X := ℝ × Time) dimension) := rfl

end
end MetricTransport
