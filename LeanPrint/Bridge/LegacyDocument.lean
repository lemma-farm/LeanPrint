import Lean

/-! Output-independent logical layout. Exported once by Lean; HTML and TeX only
choose typography, line wrapping, and pagination. Original expressions remain
available alongside this view, including the sources of chained comparisons. -/
namespace LeanPrint.Document
open Lean
private def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
private def text (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
private def flag (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false
private def array (j : Json) : Array Json := j.getArr?.toOption.getD #[]
private def kind (j : Json) := text j "kind"
private def args (j : Json) := (array (field j "args")).filterMap fun a =>
  if flag a "explicit" then some (field a "expr") else none
private def obj := Json.mkObj
private def fragmentText (value : String) : Json :=
  obj [("kind", toJson "text"), ("tex", toJson value)]
private def fragmentsOrText (j : Json) (fragmentKey textKey : String) : Array Json :=
  match field j fragmentKey with
  | .arr values =>
    if values.isEmpty then
      let value := text j textKey
      if value.isEmpty then #[] else #[fragmentText value]
    else values
  | _ => let value := text j textKey
    if value.isEmpty then #[] else #[fragmentText value]
private def binding (j : Json) :=
  if (text j "bindingTex").isEmpty then text j "nameTex" ++ " : " ++ text (field j "type") "tex"
  else text j "bindingTex"
/-- Does the displayed continuation actually name a proof instance? Inspect
semantic fragment ownership, never the spelling of TeX or hidden kernel instance
arguments. Opaque legacy text/fallback is conservative: retain the witness. -/
private partial def displayedReference (e : Json) (id : String) (allowOpaque : Bool := true) : Bool := Id.run do
  if kind e == "reference" && text (field e "target") "bindingId" == id then return true
  if kind e == "fallback" then return allowOpaque
  if kind e == "text" then return false
  if let .arr fragments := field e "fragments" then
    if !fragments.isEmpty then return fragments.any (fun child => displayedReference child id allowOpaque)
  if !(text e "tex").isEmpty then return allowOpaque
  for key in ["type", "body", "predicate", "expr", "children", "bindings", "sequenceItems"] do
    let child := field e key
    if let .arr children := child then
      if children.any (fun child => displayedReference child id allowOpaque) then return true
    else if child != Json.null && displayedReference child id allowOpaque then return true
  for arg in array (field e "args") do
    if flag arg "explicit" && displayedReference (field arg "expr") id allowOpaque then return true
  return false

/-- Shared typed-reference test for declaration parameter introductions. -/
def referencesDisplayedBinding (e : Json) (id : String) : Bool :=
  displayedReference e id

/-- Exact displayed identities, excluding opaque source/fallback guesses. -/
def referencesTypedDisplayedBinding (e : Json) (id : String) : Bool :=
  displayedReference e id false

/-- Rejecting an uncertified group must not turn a named use of a proof/class
value into an anonymous premise. Preserve its individual source binder instead. -/
private partial def nameGroupReferences (e group : Json) (remaining : Nat) : Json :=
  match remaining with
  | 0 => e
  | n + 1 =>
    let named := if referencesTypedDisplayedBinding group (text e "id") then
      e.setObjVal! "displayIndex" (toJson true) else e
    named.setObjVal! "body" (nameGroupReferences (field named "body") group n)

/-- Check every displayed role against its outer telescope. Inner printer-local
binders are scoped within a formula and are not members of `candidates`.
`owners` identifies introductions in that view, so a binder's own name does not
turn an otherwise hidden assumption into a visible use. Unsupported opaque
fallbacks remain a separate coverage issue; they do not fabricate identities. -/
def validateVisibleOuterBindings (candidates introduced : Array String)
    (views : Array (Json × Array String)) : Except String Unit := do
  for (view, owners) in views do
    for id in candidates do
      if !introduced.contains id && !owners.contains id &&
          referencesTypedDisplayedBinding view id then
        throw s!"Visible local binding {id} has no named introduction"

/-- A referenced proof or data instance is an index, not an anonymous premise. Explicit
and ordinary implicit proof binders retain their names. Synthesized proof
instances used only in hidden elaboration remain mathematical assumptions; an
instance actually named in a displayed type/value must also retain its binder. -/
private def displayIndexBinding (j : Json) :=
  flag j "displayIndex" || flag j "dependent" &&
    ((flag j "isProp" && !flag j "instance") ||
      displayedReference (field j "body") (text j "id"))
private def assumptions (j : Json) :=
  (flag j "isProp" || flag j "instance") && !displayIndexBinding j
private def relation (j : Json) := text (field j "fn") "name"
private def restricted (b p : Json) : Bool :=
  !(text b "id").isEmpty && !assumptions b && (array (field p "restrictsBinders")).isEmpty &&
    (text p "restrictsBinder" == text b "id" ||
      ((["Membership.mem", "LT.lt", "LE.le", "GT.gt", "GE.ge", "Eq", "Ne"].contains (relation p)) &&
        (args p).any (fun a => kind a == "var" && text a "id" == text b "id")))
/-- Retain free-variable identities in compact logical leaves. -/
private partial def referencedIds (e : Json) : Array String := Id.run do
  if let .arr direct := field e "references" then
    let mut result := #[]
    for item in direct do
      if let .str id := item then
        if !result.contains id then result := result.push id
    return result
  let mut result := #[]
  if kind e == "var" then
    let id := text e "id"
    if !id.isEmpty then result := result.push id
  match e with
  | .obj fields =>
    for (_, value) in fields.toList do
      for id in referencedIds value do
        if !result.contains id then result := result.push id
  | .arr values =>
    for value in values do
      for id in referencedIds value do
        if !result.contains id then result := result.push id
  | _ => pure ()
  return result
-- Keep the view small: the complete elaborated expression is retained separately.
private partial def formulaData (e : Json) : Json :=
  if let .str _ := e then e else
  let fields := ["kind", "tex", "fragments", "leanSource", "fallbackSources", "name"].filterMap fun key =>
    (e.getObjVal? key).toOption.map (key, ·)
  let fields := if let some fn := (e.getObjVal? "fn").toOption then
    fields ++ [("fn", obj [("name", field fn "name")])] else fields
  let fields := if let some sources := (e.getObjVal? "sources").toOption then
    fields ++ [("sources", toJson ((array sources).map formulaData))] else fields
  let refs := referencedIds e
  -- A summary authored without reference evidence stays that exact summary.
  -- Preserve an explicit empty list, but do not fabricate one on ingress.
  let refsField := if (e.getObjVal? "references").isOk || !refs.isEmpty then
    [("references", toJson refs)] else []
  obj (fields ++ refsField)
private def binderData (e : Json) : Json :=
  let fields := ["name", "id", "nameTex", "bindingTex", "bindingFragments", "sources", "type", "isProp", "instance", "value"].filterMap fun key =>
    (e.getObjVal? key).toOption.map fun value =>
      (key, if key == "type" || key == "value" then formulaData value else value)
  -- This is a derived view, not a change to the original binder evidence.
  -- The bridge must retain the named role within an actual universal scope.
  obj (fields ++ if kind e == "forall" && displayIndexBinding e then
    [("displayIndex", toJson true)] else [])
private def restrictedBinding (b p : Json) : Json := Id.run do
  let operands := args p
  let replacement := !flag b "bindingRestricted" &&
    text p "restrictsBinder" == text b "id" && !(text p "restrictedBindingTex").isEmpty
  -- Only membership of the witness itself supplies its domain. In particular,
  -- a type-ascribed operand in a comparison is not a replacement for the
  -- witness's type, and membership in a witness set does not introduce that set.
  let membership := !flag b "bindingRestricted" && relation p == "Membership.mem" &&
    operands.back?.any (fun a => kind a == "var" && text a "id" == text b "id")
  let tex := if replacement then text p "restrictedBindingTex"
    else if membership then text p "tex"
    else binding b ++ "\\text{ with }" ++ text p "tex"
  let fragments := if replacement then
    fragmentsOrText p "restrictedBindingFragments" "restrictedBindingTex"
  else if membership then
    fragmentsOrText p "fragments" "tex"
  else (if (fragmentsOrText b "bindingFragments" "bindingTex").isEmpty then
      #[fragmentText (binding b)] else fragmentsOrText b "bindingFragments" "bindingTex") ++
    #[fragmentText "\\text{ with }"] ++ fragmentsOrText p "fragments" "tex"
  return (binderData b).setObjVal! "bindingTex" (toJson tex)
    |>.setObjVal! "bindingFragments" (toJson fragments)
    |>.setObjVal! "bindingRestricted" (toJson true)
    |>.setObjVal! "sources" (toJson ((array (field b "sources")).push p))

/-- A profile-certified tuple introduces exactly adjacent original witnesses.
Retain every identity and decline reordered, dependent, or already refined rows. -/
private def groupedRestriction? (bindings : Array Json) (p : Json) : Option (Array Json) := do
  let ids ← (p.getObjValAs? (Array String) "restrictsBinders").toOption
  guard (ids.size == 2 && ids[0]! != ids[1]! && !(text p "restrictedBindingTex").isEmpty)
  guard (text p "restrictsBinder" == ids.back!)
  for start in [:bindings.size] do
    let stop := start + ids.size
    if stop > bindings.size then continue
    let members := bindings.extract start stop
    unless members.map (text · "id") == ids do continue
    if members.any (fun b => assumptions b || flag b "bindingRestricted" ||
        !(array (field b "sources")).isEmpty) then continue
    if members.any (fun b => (referencedIds (field b "type")).any ids.contains) then continue
    let references := referencedIds p
    if (bindings.extract stop bindings.size).any (fun b => references.contains (text b "id")) then continue
    let group := obj [("id", toJson ""), ("name", toJson ""), ("nameTex", toJson ""),
      ("type", toJson ""), ("isProp", toJson false), ("instance", toJson false),
      ("bindingTex", field p "restrictedBindingTex"),
      ("bindingFragments", field p "restrictedBindingFragments"),
      ("bindingRestricted", toJson true), ("sources", toJson (members.push p))]
    return (bindings.extract 0 start).push group ++ bindings.extract stop bindings.size
  none

private partial def flatten (e : Json) (role : String) : Array Json :=
  if text e "layout" == role && role != "equivalence" then
    let children := if role == "sequence" then (e.getObjValAs? (Array Json) "sequenceItems").toOption.getD (args e) else args e
    children.flatMap (flatten · role)
  else #[e]

partial def logicalTree (input : Json) : Json := Id.run do
  let mut e := input
  if kind e == "let" || kind e == "destructure" then
    -- Historical schema-2 lets predate the `instance` flag. A kernel let is
    -- never an instance binder; fill only this known shape at legacy ingress.
    let bindings := if kind e == "let" then
      let binding := binderData e
      let binding := if (e.getObjVal? "instance").isOk then binding else
        binding.setObjVal! "instance" (toJson false)
      toJson #[binding]
    else toJson ((array (field e "bindings")).map binderData)
    return obj [("kind", toJson "let"), ("bindings", bindings),
      ("body", logicalTree (field e "body"))]
  if kind e == "scope" then
    let mut binder := obj [("id", field e "id"), ("nameTex", toJson ""),
        ("type", toJson ""), ("bindingTex", field e "bindingTex"),
        ("bindingFragments", field e "bindingFragments"),
        ("sources", field e "sources"),
        ("isProp", toJson false), ("instance", toJson false)]
    let mut body := field e "body"
    if text e "scopeKind" == "comprehension" then
      while relation body == "And" do
        let parts := args body
        if parts.size != 2 || !restricted binder parts[0]! then break
        binder := restrictedBinding binder parts[0]!
        body := parts[1]!
    let scope := obj [("kind", toJson "scope"), ("label", field e "label"),
      ("assumptions", toJson false), ("bindings", toJson #[binder]),
      ("body", logicalTree body)]
    return if field e "scopeKind" == Json.null then scope else
      scope.setObjVal! "scopeKind" (field e "scopeKind")
  -- Archived summary-only expressions have no binder tree to decompose. Their
  -- complete authored preview is the canonical formula, not an empty scope.
  if kind e == "forall" && field e "body" == Json.null then
    return obj [("kind", toJson "formula"), ("expr", formulaData e)]
  if kind e == "forall" then
    if let some group := (e.getObjVal? "binderGroup").toOption then
      let count := (group.getObjValAs? Nat "count").toOption.getD 0
      if count > 0 then
        -- A certified compact group may not hide a proof name used by its
        -- continuation. Reuse the ordinary binder path for that entire group;
        -- the original authored group and source tree remain unchanged.
        let mut scan := e
        let introduced := (array (field group "introduced")).filterMap (fun value => value.getStr?.toOption)
        let mut proofIndex := false
        for _ in [:count] do
          let id := text scan "id"
          let required := (!flag scan "isProp" && !flag scan "instance") ||
            referencesTypedDisplayedBinding group id || displayIndexBinding scan
          proofIndex := proofIndex || (required && !introduced.contains id)
          scan := field scan "body"
        if proofIndex then
          return logicalTree ((nameGroupReferences e group count).setObjVal! "binderGroup" Json.null)
        let mut rest := e
        let mut sources := #[]
        let mut premiseTrees := #[]
        for _ in [:count] do
          premiseTrees := premiseTrees.push (logicalTree (field rest "type"))
          sources := sources.push (binderData rest)
          rest := field rest "body"
        let scope := obj [("kind", toJson "scope"), ("label", toJson (if assumptions e then "If" else "For every")),
          ("scopeKind", toJson (if assumptions e then "assumption" else "universal")),
          ("assumptions", toJson (assumptions e)),
          ("bindings", toJson #[obj [("nameTex", toJson ""),
            ("type", if assumptions e then obj [("kind", toJson "presentation"), ("tex", field group "tex"),
              ("fragments", field group "fragments")]
              else toJson ""), ("bindingTex", field group "tex"),
            ("bindingFragments", field group "fragments"),
            ("isProp", toJson (assumptions e)), ("instance", toJson false),
            ("sources", toJson sources)]]),
          ("body", logicalTree rest)]
        -- Certified groups of nonpropositional instance witnesses present
        -- structure choices, not logical universal premises. Original witness
        -- summaries remain in `sources`; the full type tree remains alongside
        -- this logical view. Honor the authored group prose here.
        -- Propositional hypotheses still retain their structured premise path.
        let structureGroup := sources.all fun source =>
          flag source "instance" && !flag source "isProp"
        return if assumptions e && !structureGroup then
          scope.setObjVal! "premises" (toJson #[obj [("kind", toJson "group"),
            ("role", toJson "sequence"), ("label", toJson ""),
            ("children", toJson premiseTrees)]])
        else scope
    let prop := assumptions e
    let mut bindings := #[]
    let mut premiseTrees := #[]
    while kind e == "forall" && assumptions e == prop && field e "binderGroup" == Json.null do
      let guard := field e "body"
      if !prop && kind guard == "forall" && flag guard "isProp" && !flag guard "dependent" && restricted e (field guard "type") then
        bindings := bindings.push (restrictedBinding e (field guard "type"))
        e := field guard "body"
      else
        if prop then premiseTrees := premiseTrees.push (logicalTree (field e "type"))
        bindings := bindings.push (binderData e)
        e := field e "body"
    let scope := obj [("kind", toJson "scope"), ("label", toJson (if prop then "If" else "For every")),
      ("scopeKind", toJson (if prop then "assumption" else "universal")),
      ("assumptions", toJson prop), ("bindings", toJson bindings), ("body", logicalTree e)]
    return if prop then scope.setObjVal! "premises" (toJson premiseTrees) else scope
  let role := text e "layout"
  if role == "binder" then
    let label := text e "label"
    let mut bindings := #[]
    while text e "layout" == "binder" && text e "label" == label do
      let aa := args e
      if aa.size != 1 || kind aa[0]! != "lambda" then break
      let binder := aa[0]!
      let conjunction := field binder "body"
      let parts := args conjunction
      if relation e == "Exists" && relation conjunction == "And" && parts.size == 2 && restricted binder parts[0]! then
        bindings := bindings.push (restrictedBinding binder parts[0]!)
        e := parts[1]!
      else
        bindings := bindings.push (binderData binder)
        e := field binder "body"
    if !bindings.isEmpty then
      -- Restrictions can follow several adjacent witnesses: ∃ C κ, 0 < C ∧
      -- 0 < κ ∧ P C κ. Move only the leading restrictions into the binder
      -- display; do not cross a universal, let, disjunction, or other claim.
      -- Attach each restriction to its last mentioned witness, so every
      -- referenced witness has already been introduced when it is displayed.
      if relation input == "Exists" then
        while relation e == "And" do
          let parts := args e
          if parts.size != 2 then break
          if let some grouped := groupedRestriction? bindings parts[0]! then
            bindings := grouped
            e := parts[1]!
            continue
          unless bindings.any (restricted · parts[0]!) do break
          let references := referencedIds parts[0]!
          let mut target := none
          for i in [:bindings.size] do
            if references.contains (text bindings[i]! "id") then target := some i
          let some i := target | break
          bindings := bindings.set! i (restrictedBinding bindings[i]! parts[0]!)
          e := parts[1]!
      let body := logicalTree e
      let label := if label == "There exist" && bindings.size == 1 then "There exists" else label
      return obj [("kind", toJson "scope"), ("label", toJson label), ("assumptions", toJson false),
        ("scopeKind", toJson (if relation input == "Exists" then "existential" else "custom")),
        ("bindings", toJson bindings), ("body", body)]
  if ["sequence", "alternatives", "equivalence"].contains role then
    let children := if role == "equivalence" then args e else flatten e role
    if role == "sequence" && children.size == 1 then
      return logicalTree children[0]!
    return obj [("kind", toJson "group"), ("role", toJson role), ("label", field e "label"),
      ("children", toJson (children.map logicalTree))]
  return obj [("kind", toJson "formula"), ("expr", formulaData e)]

private def attach (e : Json) := e.setObjVal! "logical" (logicalTree e)
private partial def attachField (f : Json) : Json := Id.run do
  let mut f := f.setObjVal! "type" (attach (field f "type"))
  if field f "sources" != Json.null then
    f := f.setObjVal! "sources" (toJson ((array (field f "sources")).map attachField))
  return f

def decorate (d : Json) : Json := Id.run do
  let mut d := d
  if kind d == "theorem" then d := d.setObjVal! "type" (attach (field d "type"))
  if kind d == "definition" then
    let mut value := field d "definition"
    if field value "presentation" != Json.null then
      value := value.setObjVal! "presentation" (attach (field value "presentation"))
    d := d.setObjVal! "definition" (value.setObjVal! "body" (attach (field value "body")))
  if kind d == "structure" then
    d := d.setObjVal! "fields" (toJson ((array (field d "fields")).map attachField))
    if field d "fieldPresentation" != Json.null then
      d := d.setObjVal! "fieldPresentation" (toJson ((array (field d "fieldPresentation")).map attachField))
    d := d.setObjVal! "parents" (toJson ((array (field d "parents")).map fun p =>
      p.setObjVal! "fields" (toJson ((array (field p "fields")).map attachField))))
  return d.setObjVal! "logicalPresentation" (toJson (1 : Nat))
end LeanPrint.Document
