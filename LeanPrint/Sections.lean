import Lean

/-! Titled document sections use real Lean sections. The title is a scoped
option, so ending a nested section restores its parent's heading automatically. -/
open Lean Elab Command

register_option LeanPrint.sectionTitle : String := {
  defValue := ""
  descr := "Mathematical document title of the enclosing Lean section"
}

namespace LeanPrint

def sectionHeading : CoreM (Option (String × Bool)) := do
  let opts ← getOptions
  return if opts.contains `LeanPrint.sectionTitle then some (sectionTitle.get opts, false) else none

syntax (name := titledSection) "@[" &"tex" str "]" ppLine "section" (ppSpace ident)? : command

@[command_elab titledSection]
def elabTitledSection : CommandElab
  | `(@[tex $title:str] section $[$name:ident]?) => do
    elabCommand (← `(section $[$name:ident]?))
    modifyScope fun scope => { scope with opts := sectionTitle.set scope.opts title.getString }
  | _ => throwUnsupportedSyntax

end LeanPrint
