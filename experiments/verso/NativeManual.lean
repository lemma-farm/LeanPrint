import VersoManual

open Lean Verso Doc
open Verso.Genre Manual

namespace LeanPrintExperiment

/-- A minimal source-literate payload; the source is deliberately distinct from TeX. -/
structure MathPayload where
  source : String
  latex : String
  binding : String
deriving ToJson, FromJson, Repr, BEq

block_extension Block.leanPrintMath (payload : MathPayload) where
  data := toJson payload
  traverse _ _ _ := pure none
  extraCssFiles := Std.HashSet.ofArray #[
    { filename := "leanprint-math.css",
      contents := { css := ".leanprint-math { border-left: 3px solid teal; padding: .5em; }" } }
  ]
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match fromJson? (α := MathPayload) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok payload =>
        pure {{<div class="leanprint-math" data-source={{payload.source}} data-binding={{payload.binding}}>
          <code class="math display">{{payload.latex}}</code>
        </div>}}
  toTeX :=
    some <| fun _ _ _ data _ => do
      match fromJson? (α := MathPayload) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok payload =>
        pure (.raw ("\\[" ++ payload.latex ++ "\\]"))

def sample : MathPayload :=
  { source := "fun x => x + x", latex := "x+x", binding := "Math.add" }

def chapter : Part Manual := .mk
  #[.text "First chapter"] "First chapter" none
  #[.other (Block.leanPrintMath sample) #[]]
  #[]

def document : Part Manual := .mk
  #[.text "Native extension experiment"] "Native extension experiment" none
  #[] #[chapter]

def main : IO UInt32 :=
  manualMain document
    (options := [])
    (config := { destination := "/home/jaume/Projects/LeanPrint/experiments/verso/output",
                 emitTeX := true, emitHtmlSingle := .immediately,
                 emitHtmlMulti := .no, htmlDepth := 2 })

end LeanPrintExperiment

def main : IO UInt32 := LeanPrintExperiment.main
