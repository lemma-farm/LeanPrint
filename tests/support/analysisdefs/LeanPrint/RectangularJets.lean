import AnalysisDefs.Analysis.RectangularJets
import LeanPrint.Registry

run_cmd LeanPrint.addView ``AnalysisDefs.Analysis.mixedDerivativeWithin {
  kind := "template"
  tex := r"(\partial_{1,@2@}^{@0@}\partial_{2,@3@}^{@1@}@4@)(@5@,@6@)"
  arity := 7 }
run_cmd LeanPrint.addView ``AnalysisDefs.Analysis.HasCommonHolomorphicExtension {
  kind := "symbol", tex := r"\mathsf{CommonHolomorphicExtension}" }
