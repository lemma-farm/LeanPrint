import AnalysisDefs.Analysis.TimeFirst
import LeanPrint.Notation
import LeanPrint.Registry

run_cmd LeanPrint.addView `AnalysisDefs.TimeFirst.timeDerivative {kind := "template", tex := "\\partial_t @0@(@1@,@2@)", arity := 3}
run_cmd LeanPrint.addView `AnalysisDefs.TimeFirst.spatialDerivative {kind := "template", tex := "D_x @0@(@1@,@2@)", arity := 3}
