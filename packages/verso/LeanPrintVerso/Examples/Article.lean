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

private def beforeStyle : String := r###"\documentclass[11pt,a4paper,fleqn]{article}
\usepackage{fontspec}
\directlua{luaotfload.add_fallback("leanprint", {"DejaVuSans:mode=node;", "LatinModernMath:mode=node;"})}
\setmainfont[RawFeature={fallback=leanprint}]{DejaVu Serif}
\setsansfont[RawFeature={fallback=leanprint}]{DejaVu Sans}
\setmonofont[RawFeature={fallback=leanprint}]{DejaVu Sans Mono}
\usepackage[left=36mm,right=19mm,top=21mm,bottom=21mm,headheight=14pt]{geometry}
\usepackage[expansion=false]{microtype}
\usepackage{xcolor,amsmath,amssymb,fancyhdr,enumitem,hyperref,needspace,mdframed}
\usepackage{breqn}
\setlength{\mathindent}{0pt}
% Presentation packages and mathematical macros follow.
PRESENTATION_PACKAGES
"###

private def afterStyle : String := r###"\hypersetup{colorlinks=true,linkcolor=ink,urlcolor=ink}
\pagestyle{fancy}\fancyhf{}\fancyfoot[L]{\footnotesize\color{muted}LeanPrint}\fancyfoot[R]{\footnotesize\thepage}
\renewcommand{\headrulewidth}{0.3pt}
\raggedbottom\raggedright\setlength{\emergencystretch}{3em}
\setlength{\parindent}{0pt}\setlength{\parskip}{0pt}
"###

/-- Assemble the sample article around the shared TeX body. -/
def renderWithTrace (document : PlannedDocument) (options : TeXBody.Options := {}) : Except String Result := do
  let rendered ← TeXBody.renderWithTrace document options
  let initial := (beforeStyle.replace "PRESENTATION_PACKAGES" document.assets.texPreamble)
    ++ TeXBody.defaultStyle ++ afterStyle
  let output := TeX.seq #[.raw initial, .raw "\\begin{document}\n",
    .raw "{\\fontsize{20}{24}\\selectfont\\bfseries\\color{ink}",
    TeXBody.escapedText document.assets.glyphs document.title, .raw "\\par}\n",
    rendered.body, .raw "\\end{document}\n"]
  return {document := output, trace := rendered.trace}

def render (document : PlannedDocument) (options : TeXBody.Options := {}) : Except String String :=
  renderWithTrace document options |>.map Result.asString

end LeanPrintVerso.Examples.Article
