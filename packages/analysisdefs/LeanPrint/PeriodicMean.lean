import AnalysisDefs.Analysis.PeriodicMean
import LeanPrint.Notation
import LeanPrint.Registry

run_cmd LeanPrint.addView `AnalysisDefs.Analysis.periodAverage {kind := "template", tex := "\\langle @1@\\rangle_{@0@}", arity := 2}
run_cmd LeanPrint.addView `AnalysisDefs.Analysis.integralPrimitive {kind := "symbol", tex := "\\mathcal I_0"}
run_cmd LeanPrint.addView `AnalysisDefs.Analysis.centeredUnitPrimitive {kind := "symbol", tex := "\\mathcal I_{0,0}"}
