import AnalysisDefs.Analysis.MomentMatrix
import LeanPrint.Export

/-! Show the matrix's actual integral entries, including its measure and the
ordered test/trial families. No square-matrix or sesquilinear convention is hidden
behind a generic symbol. Paper-specific matrix names belong to their wrappers. -/

run_cmd LeanPrint.addView (`expand ++ ``AnalysisDefs.Analysis.integralPairingMatrix) { kind := "expand", tex := "" }
