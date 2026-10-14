import AnalysisDefs.Analysis.JetBounds
import LeanPrint.Export

/-! The estimates are rendered from their definitions so that the quantifier order,
scale convention and all constants remain visible in PDF and live preview. -/

run_cmd LeanPrint.addView (`expand ++ ``AnalysisDefs.Analysis.finiteDerivativeBound) { kind := "expand", tex := "" }
run_cmd LeanPrint.addView (`expand ++ ``AnalysisDefs.Analysis.powerFlat) { kind := "expand", tex := "" }
run_cmd LeanPrint.addView (`expand ++ ``AnalysisDefs.Analysis.allDerivativesPowerFlat) { kind := "expand", tex := "" }
