import LeanPrint.Export

/-! The default reference mode must not require Math.lean or any pretty rule. -/
namespace ReferenceFixture

/-- All fields, including conditions and function-valued fields, remain literal. -/
structure Packet where
  payload : String
  process : String → String
  valid : payload.length < 100

/-- A name with no mathematical rendering. -/
def decode (p : Packet) : String := p.process p.payload

local notation "packetText" p => decode p
local infix:60 " ~~ " => String.append

section
variable (tag : String)

/-- Section variables must remain available in the elaborated signature. -/
def prefixed (s : String) := tag ++ s
end

private def privateText : String := "<script>alert('literal')</script>"

-- Export mode names must be contextual keywords, not reserved identifiers.
def metadata (reference title pretty : String) := reference ++ title ++ pretty

theorem decode_eq (p : Packet) : decode p = p.process p.payload := rfl

end ReferenceFixture

#export_document "output/pdf/reference-tests.json" title "Literal reference fixture"
