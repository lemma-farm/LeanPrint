import LeanPrintVerso.Manual
import VersoManual

/-! Opt-in Manual embedding for a host-owned reading panel. The native child
blocks remain as static HTML and TeX; a host may mount the separate browser
runtime over one named container with its own navigation callbacks. -/

open Lean Verso Doc
open Verso.Genre Manual

namespace LeanPrintVerso.Interactive

open LeanPrint.Core

private def singletonPlan (d : PlannedDeclaration) (assets : Assets) : PlannedDocument :=
  { title := d.original.title, assets,
    blocks := #[.declaration d], coverage := default }

block_extension Block.panel (plan : PlannedDocument) (instanceKey : String) where
  data := Json.mkObj [("plan", toJson plan), ("instanceKey", toJson instanceKey)]
  traverse _ _ _ := pure none
  toHtml := some <| fun _ goB _ data content => do
    let plan ← match data.getObjVal? "plan" with
      | .ok value => pure value
      | .error e => Verso.reportError e; pure Json.null
    let instanceKey := (data.getObjValAs? String "instanceKey").toOption.getD ""
    let safeJson := plan.compress.replace "<" "\\u003c"
    let staticHtml ← content.mapM goB
    pure <| .tag "div" #[("class", "leanprint-interactive"),
        ("data-leanprint-instance", instanceKey)] (.seq #[
      .tag "script" #[("type", "application/json"),
        ("class", "leanprint-plan")] (.text false safeJson),
      .tag "div" #[("class", "leanprint-static")] (.seq staticHtml)])
  toTeX := some <| fun _ goB _ _ content => content.mapM goB

/-- Embed the complete declaration. `instanceKey` names only this placement;
the host supplies its own callbacks to `mountLeanPrint` for this container. -/
def declaration (d : PlannedDeclaration) (instanceKey : String)
    (assets : Assets := {}) : Doc.Block Genre.Manual :=
  let embedded := LeanPrintVerso.Manual.embedDeclaration d
  .other (Block.panel (singletonPlan d assets) instanceKey) embedded.blocks

/-- Register the browser runtime IIFE only for documents that opt in. The
caller supplies the build artifact; this Lean package has no JS build dep. -/
def withRuntimeAsset (config : RenderConfig) (script : String) : RenderConfig :=
  { config with extraJsFiles := config.extraJsFiles.insert {
      filename := s!"leanprint-runtime-{hash script}.js", defer := true,
      contents := ⟨script⟩, sourceMap? := none } }

end LeanPrintVerso.Interactive
