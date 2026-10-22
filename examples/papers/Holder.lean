import LeanPrint.Presentation
import LeanPrint.Export
import Mathlib.Topology.MetricSpace.HolderNorm

/-! A compact example using a declaration from Mathlib. The domain, hypotheses,
and infimum are extracted from `eHolderNorm`; the annotations only choose its
mathematical notation and expand the defining Hölder condition. -/

attribute [local tex_expand] HolderWith
attribute [local tex_notation r"[@f@]_{C^{@r@}(@X@)}"] eHolderNorm

#render eHolderNorm as "Hölder seminorm"
