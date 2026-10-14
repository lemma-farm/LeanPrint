import LeanPrint.Mathematics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Conventional symbols for the standard flat glue and smooth step.
The definitions are exported explicitly wherever these constructions are used:
θ(x)=0 for x≤0 and exp(-1/x) otherwise; σ(x)=θ(x)/(θ(x)+θ(1-x)). -/

run_cmd LeanPrint.addView ``expNegInvGlue {kind := "symbol", tex := "\\theta"}
run_cmd LeanPrint.addView ``Real.smoothTransition {kind := "symbol", tex := "\\sigma"}
