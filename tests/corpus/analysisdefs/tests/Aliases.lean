import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command Term

namespace AliasTests

-- Namespace shortening must not turn these into apparently circular definitions.
namespace Original
def region := Set.Ici (0 : ℝ)
def shifted (x : ℝ) := x + 2
@[tex_name "K"] def named : ℝ := 7
@[tex_name "O"] opaque hidden : ℝ
end Original

namespace Middle
abbrev region := Original.region
end Middle

namespace Local
abbrev region := Middle.region
def shifted (x : ℝ) := Original.shifted x
@[tex_name "K"] abbrev named := Original.named
@[tex_name "O"] abbrev hidden := Original.hidden
-- A noncolliding name should stay an ordinary reference to a named concept.
def other := Original.named
end Local

#render Original.region
#render Original.shifted
#render Middle.region
#render Local.region
#render Local.shifted
#render Local.named
#render Local.hidden
#render Local.other

elab "#alias_body " n:ident " contains " expected:str : command => do
  let body ← liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo n
    let (j, _) ← ((LeanPrint.declaration name).run {}).run {}
    match j.getObjVal? "definition" >>= (·.getObjVal? "body") >>= (·.getObjValAs? String "tex") with
    | .ok body => pure body
    | .error err => throwError err
  unless (body.splitOn expected.getString).length > 1 do
    throwError "Expected {expected.getString} in definition body {body}"

#alias_body Local.region contains "0"
#alias_body Local.shifted contains "2"
#alias_body Local.named contains "AliasTests.Original.named"
#alias_body Local.hidden contains "AliasTests.Original.hidden"
#alias_body Local.other contains "K"

-- The editor exposes source declarations without explicit #render commands.
namespace LiveOriginal
def threshold : ℝ := 3
end LiveOriginal
namespace LiveAlias
abbrev threshold := LiveOriginal.threshold
end LiveAlias
set_option LeanPrint.exposeLocalDeclarations true in
#alias_body LiveAlias.threshold contains "3"

-- Type abbreviations expand; intentional symbols and ordinary definitions do not.
abbrev Scalar := ℝ
abbrev Field (α : Type) := α → Scalar
@[tex_name "X"] abbrev NamedSpace := ℝ
@[tex_notation r"\mathcal{Y}"] abbrev TemplateSpace := ℝ
@[tex_notation r"A+B" (prec := 65)] def templateValue : ℝ := 0
def DeliberateSpace := ℝ
#render DeliberateSpace

elab "#alias_render " t:term " contains " expected:str : command => do
  let text ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn expected.getString).length > 1 do
    throwError "Expected {expected.getString} in {text}"

#alias_render Scalar contains r"\mathbb R"
#alias_render (Field ℝ) contains r"\mathbb R"
#alias_render NamedSpace contains "X"
#alias_render TemplateSpace contains r"\mathcal{Y}"
#alias_render DeliberateSpace contains "DeliberateSpace"
#alias_render (templateValue * templateValue) contains "(A+B)"

-- Explicit expansion works for constants as well as applications, but never
-- expands a definition's own left-hand side.
@[tex_name "Z", tex_expand] def expandedConstant : ℝ := 11
#alias_render expandedConstant contains "11"
elab "#expanded_signature" : command => do
  let lhs ← liftTermElabM do
    let (j, _) ← ((LeanPrint.declaration ``expandedConstant).run {}).run {}
    match j.getObjVal? "definition" >>= (·.getObjValAs? String "lhs") with
    | .ok lhs => pure lhs
    | .error err => throwError err
  unless lhs == "Z" do throwError "Definition signature expanded to {lhs}"
#expanded_signature

end AliasTests
