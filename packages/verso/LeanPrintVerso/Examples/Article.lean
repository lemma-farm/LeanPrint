import LeanPrintVerso.TeXBody
import LeanPrintVerso.TeXTemplate

/-! Example article host for the reusable native Verso TeX projection.
This is a convenient tested PDF template, not the document model required by
LeanPrint. Other Verso genres and publication hosts own their own wrapper. -/
namespace LeanPrintVerso.Examples.Article
open LeanPrint.Core Verso.Output

structure Result where
  document : TeX
  trace : Array Lean.Json

def Result.asString (result : Result) : String := result.document.asString

inductive FontFamily where
  | latinModern | dejavu
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson

/-- Physical choices owned by the example article, separate from shared
presentation selection and from the embeddable body's layout options. -/
structure Style where
  fontFamily : FontFamily := .latinModern
  bodySize : Nat := 11
  runningHeadings : Bool := true
  deriving Lean.ToJson, Lean.FromJson

/-- Variable-only Jinja template, embedded at build time. -/
def defaultTemplate : String := include_str "Article.tex.jinja"

private def articleStyle : String := include_str "Article.sty"

/-- Continuation metadata is a host concern. Resolve the shared body's public
labels, including host namespaces, without walking its mathematical content. -/
private partial def pageHeadings (blocks : Array PlannedBlock) (glyphs : Lean.Json)
    (options : TeXBody.Options) : TeX := .seq <| blocks.map fun
  | .declaration value =>
    .seq #[.command "PrintRegisterDeclaration" #[] #[
      .raw (TeXBody.declarationLabel value options),
      .raw (TeXBody.declarationEndLabel value options),
      TeXBody.escapedText glyphs value.original.title], .raw "\n"]
  | .attachedDeclarations owner attachments =>
    .seq #[pageHeadings #[.declaration owner] glyphs options,
      .seq <| attachments.map fun item => .seq #[.command "PrintRegisterDeclaration" #[] #[
        .raw (TeXBody.declarationLabel item.declaration options),
        .raw (TeXBody.declarationEndLabel item.declaration options),
        TeXBody.escapedText glyphs (owner.original.title ++ " — " ++ item.caption)], .raw "\n"]]
  | .section _ _ _ children => pageHeadings children glyphs options
  | .editorialGroup _ _ _ children => pageHeadings children glyphs options
  | .inclusion _ children => pageHeadings children glyphs options
  | _ => .empty

/-- Assemble the sample article around the shared TeX body. -/
def renderWithTrace (document : PlannedDocument) (options : TeXBody.Options := {})
    (style : Style := {}) (template : String := defaultTemplate) : Except String Result := do
  unless [10, 11, 12].contains style.bodySize do
    throw "Article bodySize must be 10, 11 or 12 points"
  let rendered ← TeXBody.renderWithTrace document options
  let (roman, sans, mono) := match style.fontFamily with
    | .latinModern => ("Latin Modern Roman", "Latin Modern Sans", "Latin Modern Mono")
    | .dejavu => ("DejaVu Serif", "DejaVu Sans", "DejaVu Sans Mono")
  let output ← TeXTemplate.render template #[
    ("body_size", .raw (toString style.bodySize)),
    ("main_font", .command "setmainfont" #[.raw "RawFeature={fallback=leanprint}"] #[.raw roman]),
    ("sans_font", .command "setsansfont" #[.raw "RawFeature={fallback=leanprint}"] #[.raw sans]),
    ("mono_font", .command "setmonofont" #[.raw "RawFeature={fallback=leanprint}"] #[.raw mono]),
    ("presentation_packages", .raw document.assets.texPreamble),
    ("component_style", .raw TeXBody.defaultStyle), ("article_style", .raw articleStyle),
    ("running_headings", if style.runningHeadings then .empty else .raw "\\fancyhead[L]{}\n"),
    ("registrations", pageHeadings document.blocks document.assets.glyphs options),
    ("title", TeXBody.escapedText document.assets.glyphs document.title),
    ("body", rendered.body)]
  return {document := output, trace := rendered.trace}

def render (document : PlannedDocument) (options : TeXBody.Options := {})
    (style : Style := {}) (template : String := defaultTemplate) : Except String String :=
  renderWithTrace document options style template |>.map Result.asString

end LeanPrintVerso.Examples.Article
