import LeanPrintVerso.TeXBody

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

private def beforeStyle (style : Style) : String :=
  let (roman, sans, mono) := match style.fontFamily with
    | .latinModern => ("Latin Modern Roman", "Latin Modern Sans", "Latin Modern Mono")
    | .dejavu => ("DejaVu Serif", "DejaVu Sans", "DejaVu Sans Mono")
  (r###"\documentclass[BODY_SIZEpt,a4paper,fleqn]{article}
\usepackage{fontspec}
\directlua{luaotfload.add_fallback("leanprint", {"DejaVuSans:mode=node;", "LatinModernMath:mode=node;"})}
\setmainfont[RawFeature={fallback=leanprint}]{ROMAN_FONT}
\setsansfont[RawFeature={fallback=leanprint}]{SANS_FONT}
\setmonofont[RawFeature={fallback=leanprint}]{MONO_FONT}
\usepackage[left=36mm,right=19mm,top=21mm,bottom=21mm,headheight=14pt]{geometry}
\usepackage[expansion=false]{microtype}
\usepackage{xcolor,amsmath,amssymb,fancyhdr,enumitem,hyperref,needspace,mdframed}
\usepackage{breqn,refcount}
\setlength{\mathindent}{0pt}
% Presentation packages and mathematical macros follow.
PRESENTATION_PACKAGES
"###).replace "BODY_SIZE" (toString style.bodySize)
    |>.replace "ROMAN_FONT" roman |>.replace "SANS_FONT" sans |>.replace "MONO_FONT" mono

private def afterStyle : String := r###"\hypersetup{colorlinks=true,linkcolor=ink,urlcolor=ink}
\pagestyle{fancy}\fancyhf{}\fancyfoot[L]{\footnotesize\color{muted}LeanPrint}\fancyfoot[R]{\footnotesize\thepage}
% The body emits section marks at their actual page positions. Page references
% detect declarations continued from a preceding page; registrations stay out
% of the body's measurement boxes.
\renewcommand{\PrintSectionMark}[1]{\markboth{#1}{#1}}
\newcommand{\PrintContinuationChecks}{}
\makeatletter
\newcommand{\PrintRegisterDeclaration}[3]{\g@addto@macro\PrintContinuationChecks{%
  \ifnum\getpagerefnumber{#1}>0
    \ifnum\getpagerefnumber{#1}<\value{page}\ifnum\getpagerefnumber{#2}<\value{page}\else\def\PrintContinuedName{#3}\fi\fi
  \fi}}
\makeatother
\newcommand{\PrintPageHeading}{\begingroup\def\PrintContinuedName{}\PrintContinuationChecks\ifx\PrintContinuedName\empty\nouppercase{\rightmark}\else\textsf{\PrintContinuedName}\enspace\textnormal{(continued)}\fi\endgroup}
\fancyhead[L]{\footnotesize\color{muted}\PrintPageHeading}
\renewcommand{\headrulewidth}{0.3pt}
\raggedbottom\raggedright\setlength{\emergencystretch}{3em}
\setlength{\parindent}{0pt}\setlength{\parskip}{0pt}
"###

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
    (style : Style := {}) : Except String Result := do
  unless [10, 11, 12].contains style.bodySize do
    throw "Article bodySize must be 10, 11 or 12 points"
  let rendered ← TeXBody.renderWithTrace document options
  let initial := ((beforeStyle style).replace "PRESENTATION_PACKAGES" document.assets.texPreamble)
    ++ TeXBody.defaultStyle ++ afterStyle
  let output := TeX.seq #[.raw initial,
    if style.runningHeadings then .empty else .raw "\\fancyhead[L]{}\n",
    pageHeadings document.blocks document.assets.glyphs options,
    .raw "\\begin{document}\n",
    .raw "{\\fontsize{20}{24}\\selectfont\\bfseries\\color{ink}",
    TeXBody.escapedText document.assets.glyphs document.title, .raw "\\par}\n",
    rendered.body, .raw "\\end{document}\n"]
  return {document := output, trace := rendered.trace}

def render (document : PlannedDocument) (options : TeXBody.Options := {})
    (style : Style := {}) : Except String String :=
  renderWithTrace document options style |>.map Result.asString

end LeanPrintVerso.Examples.Article
