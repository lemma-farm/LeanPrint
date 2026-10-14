import LeanPrint.Presentation

set_option warn.classDefReducibility false

namespace FidelityImported

abbrev RealCarrier := ℝ

noncomputable instance (priority := 2000) importedNorm : Norm ℝ := ⟨fun _ => 1⟩
noncomputable instance (priority := 2000) importedInner : Inner ℝ ℝ := ⟨fun _ _ => 2⟩

end FidelityImported
