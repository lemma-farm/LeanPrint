import LeanPrint.Mathematics
import LeanPrint.Export

/-! Executable adaptation of the captured AnalysisDefs examples/RenderGuide.lean.
The original file and license remain in tests/corpus; this enables its commented
export command without modifying the frozen fixture or its source checkout. -/

@[tex "Basic definitions"] section
#render Function.Injective as "Injective maps"
#render Nat.add_comm as "Commutativity of addition"
end

#export_document pretty "output/pdf/render-guide.json" title "A short guide"
