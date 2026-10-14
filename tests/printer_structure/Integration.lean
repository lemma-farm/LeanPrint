import LeanPrint.Compile
import LeanPrint.Presentation

/-! Independent source-to-plan regression for structured mathematical ownership. -/
namespace PrinterIntegration

@[tex_name "x"] def leftX : Nat := 1
@[tex_name "x"] def rightX : Nat := 1

@[tex "Identical typography, distinct constants"]
theorem constants : leftX = rightX := rfl

@[tex "Repeated local occurrence"]
theorem repeated (x : Nat) : x = x := rfl

@[tex "Shadowed local scopes"]
theorem shadowed (x : Nat) : (∀ x : Nat, x = x) ∧ x = x := ⟨fun _ => rfl, rfl⟩

@[tex "Literal ownership"]
theorem literalBoundary : (0 : Nat) = 0 := rfl

@[tex "Destructured parameter"]
def sumPair (p : Nat × Nat) : Nat :=
  let (x, y) := p
  x + y

@[tex "Nested destructured parameter"]
def sumTriple (p : Nat × (Nat × Nat)) : Nat :=
  let (x, q) := p
  let (y, z) := q
  x + y + z

@[tex "Declaration-local binder spelling", tex_name "R" names := (x := "u")]
theorem renamed (x : Nat) : x = x := rfl

@[tex "Unsupported source provenance"]
def unsupported : String := "x_<&>"

def foreignFunction (n : Nat) : Nat := n

@[tex "Unknown operands in a grouped comparison"]
theorem groupedFallback : foreignFunction 0 ≤ foreignFunction 1 ∧ foreignFunction 1 ≤ foreignFunction 2 := by
  simp [foreignFunction]

axiom ForeignType : Type

@[tex "Unknown binder type"]
theorem unknownBinder (q : ForeignType) : q = q := rfl

@[tex_name "q"] def phase : Nat := 0
@[tex_name "F"] def phaseFn (n : Nat) : Nat := n

@[tex "Earlier expression dispatcher"]
theorem earlierRule : phase = phase := rfl

@[tex "Earlier application dispatcher"]
theorem earlierAppRule : phaseFn 0 = 0 := rfl

open LeanTeX in
latex_pp_const_rule phase := pure (LatexData.atomString "r")

open LeanTeX in
latex_pp_app_rules (const := phaseFn)
  | _, #[arg] => return LatexData.atomText tex!"G({← latexPP arg})"

@[tex "Later expression dispatcher"]
theorem laterRule : phase = phase := rfl

@[tex "Later application dispatcher"]
theorem laterAppRule : phaseFn 0 = 0 := rfl

end PrinterIntegration

#export_document pretty "output/acceptance/printer-integration-raw.json" title "Printer ownership raw evidence"

#export_document plan "output/acceptance/printer-integration-plan.json" title "Printer ownership integration"
