import Math
import AnalysisDefsTargets.NavierStokes

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option LeanPrint.compact true

-- The source places definitions and statement components in manuscript order.
#export_document pretty "output/pdf/navier-stokes.json"
  title "Finite time blowup for Navier–Stokes"
