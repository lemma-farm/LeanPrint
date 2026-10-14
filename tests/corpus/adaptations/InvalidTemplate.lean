import LeanPrint.Compile

/-! A source-authored unresolved template must fail at the compiler/export
boundary. This adaptation tests the same publication rejection as the frozen
Python mutation without asking a TeX backend to parse printer sentinel text. -/

namespace CorpusInvalidTemplate

@[tex "Unresolved name", tex_name "{@0@}"]
def badName : Nat := 0

end CorpusInvalidTemplate

#export_document plan "output/acceptance/invalid-template-should-not-exist.json"
  title "Invalid template must never be published"
