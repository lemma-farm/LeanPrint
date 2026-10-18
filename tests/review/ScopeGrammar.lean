import LeanPrint.Core.Decode

/-! Scope grammar is shared by every backend and selected by semantic kind.
The wording examples are independently specified, not copied renderer output. -/
namespace ScopeGrammar
open Lean LeanPrint.Core

private def x : Binding := {
  id := "outer/x", name := "x", type := {tex := "X"},
  display := {tex := "x : X", references := #["outer/x"]} }
private def y : Binding := {
  id := "inner/x", name := "x", type := {tex := "Y", references := #[x.id]},
  display := {tex := "x : Y", references := #[x.id, "inner/x"]} }
private def p : Logical := .formula {tex := "P(x)", references := #[x.id]}
private def q : Logical := .formula {tex := "Q(x)", references := #[x.id]}
private def conditions (label : String) : Logical := .group .sequence label #[p, q]
private def comprehension : ScopeHeader := {kind := .comprehension}

#guard match planLogical (.scope comprehension #[x] (conditions "The following hold")) with
  | .scope "Consists of" false bindings "such that the following hold"
      (.group .sequence "" children) false false =>
    bindings.map (·.id) == #[x.id] && children.size == 2 &&
    bindings[0]!.formula.references == #[x.id]
  | _ => false

-- Changing the caption cannot change the grammatical meaning of a scope.
#guard match planLogical (.scope {comprehension with label := "Has precisely the elements"}
    #[x] (conditions "The following hold")) with
  | .scope "Has precisely the elements" false _ "such that the following hold" _ _ _ => true
  | _ => false
#guard match planLogical (.scope {kind := .custom, label := "Consists of"}
    #[x] (conditions "The following hold")) with
  | .scope _ false _ "the following hold" _ _ _ => true
  | _ => false

private def hasContinuation (header : ScopeHeader) (body : Logical) (expected : String) : Bool :=
  match planLogical (.scope header #[x] body) with
  | .scope _ false _ continuation _ _ _ => continuation == expected
  | _ => false

-- One condition keeps no spurious list heading; unlabeled lists still connect.
#guard hasContinuation comprehension p "such that"
#guard hasContinuation comprehension (.group .sequence "The following hold" #[p]) "such that"
#guard hasContinuation comprehension (conditions "") "such that"
#guard hasContinuation {kind := .existential} (conditions "") "such that"
#guard hasContinuation {kind := .existential} (conditions "The following hold")
  "such that the following hold"
#guard hasContinuation {kind := .universal} (conditions "The following hold") "the following hold"
#guard hasContinuation {kind := .custom, label := "For almost every"}
  (conditions "The following hold") "the following hold"
#guard hasContinuation {kind := .universal} p ""

-- Supplied wording is authoritative; remove only its exact duplicate heading.
#guard match planLogical (.scope {comprehension with
    continuation := "such that the following hold", inferContinuation := false}
    #[x] (conditions "The following hold")) with
  | .scope _ _ _ "such that the following hold" (.group .sequence "" children) _ _ =>
    children.size == 2
  | _ => false
#guard match planLogical (.scope {comprehension with
    continuation := "such that", inferContinuation := false}
    #[x] (conditions "Additional conditions")) with
  | .scope _ _ _ "such that" (.group .sequence "Additional conditions" _) _ _ => true
  | _ => false
#guard hasContinuation {comprehension with inferContinuation := false} p ""

private def dependent : Logical := .formula {tex := "R(x,x)", references := #[x.id, y.id]}
private def alternating : Logical := .scope comprehension #[x]
  (.scope {kind := .universal} #[y] dependent)
#guard (validateLogical alternating).isOk
#guard match planLogical alternating with
  | .scope _ false outer "such that" (.scope "For every" false inner "" (.formula body) _ false)
      false false =>
    outer.map (·.id) == #[x.id] && inner.map (·.id) == #[y.id] &&
    body.references == #[x.id, y.id]
  | _ => false
#guard match planLogical (.scope {kind := .existential} #[x]
    (.scope {kind := .universal} #[y] dependent)) with
  | .scope "There exists" _ _ "such that" (.scope "For every" ..) _ true => true
  | _ => false
#guard match planLogical (.scope {kind := .universal} #[x]
    (.scope {kind := .existential} #[y] dependent)) with
  | .scope "For every" _ _ "" (.scope "There exists" ..) _ true => true
  | _ => false

-- A flowing introduction keeps the quantifier order and dependency evidence,
-- followed by the original ordered list. No mathematical clauses are flattened.
private def quantifiedList : Logical := .scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y]
    (.group .sequence "The following hold" #[dependent, p]))
#guard (validateLogical quantifiedList).isOk
#guard match planLogical quantifiedList with
  | .scope "There exists" false outer "such that"
      (.scope "For every" false inner "the following hold"
        (.group .sequence "" #[.formula first, .formula second]) false false) false true =>
    outer.map (·.id) == #[x.id] && inner.map (·.id) == #[y.id] &&
    inner[0]!.formula.references == #[x.id, y.id] &&
    first.tex == "R(x,x)" && first.references == #[x.id, y.id] &&
    second.tex == "P(x)" && second.references == #[x.id]
  | _ => false

private def joins (node : Logical) : Bool := match planLogical node with
  | .scope _ _ _ _ _ _ join => join
  | _ => false

-- Two introductions and four bindings is the structural budget. Actual formula
-- width remains the renderer's responsibility, so it never changes semantics.
private def extra (id : String) : Binding := {
  id, name := id, type := {tex := "X"}, display := {tex := id, references := #[id]} }
private def fourBindings : Logical := .scope {kind := .universal} #[x, extra "a"]
  (.scope {kind := .existential} #[y, extra "b"] dependent)
private def fiveBindings : Logical := .scope {kind := .universal} #[x, extra "a", extra "b"]
  (.scope {kind := .existential} #[y, extra "c"] dependent)
#guard (validateLogical fourBindings).isOk && joins fourBindings
#guard (validateLogical fiveBindings).isOk && !joins fiveBindings
#guard !joins (.scope {kind := .existential} #[]
  (.scope {kind := .universal} #[y] dependent))
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y]
    (.scope {kind := .existential} #[] dependent)))
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y] (.group .alternatives "Either" #[p, q])))
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y] (.group .equivalence "Equivalent" #[p, q])))
#guard match planLogical (.scope {kind := .universal} #[x]
    (.scope {kind := .universal} #[y] dependent)) with
  | .scope _ _ _ _ _ _ true => true
  | _ => false

private def h : Binding := {
  id := "proof/h", name := "h", kind := .hypothesis,
  type := {tex := "H(x)", references := #[x.id]},
  display := {tex := "h : H(x)", references := #[x.id, "proof/h"]} }
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .assumption} #[h] p))
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y] (.assumption {kind := .assumption} #[h] #[p] q)))
#guard !joins (.scope {kind := .existential} #[x]
  (.scope {kind := .universal} #[y]
    (.letBindings #[{extra "z" with value := some {tex := "f(x)", references := #[x.id]}}] dependent)))
-- Assumption and let boundaries keep their introductions and child order.
#guard match planLogical (.scope comprehension #[x]
    (.assumption {kind := .assumption} #[h] #[p] q)) with
  | .scope _ _ _ "such that" (.assumption "Assume that" bindings premises "" (.formula f)) _ false =>
    bindings.map (·.id) == #[h.id] && premises.size == 1 && f.tex == "Q(x)"
  | _ => false
#guard match planLogical (.scope comprehension #[x]
    (.letBindings #[{y with value := some {tex := "f(x)", references := #[x.id]}}] dependent)) with
  | .scope _ _ _ "" (.letBindings "Let" bindings (.formula f)) _ false =>
    bindings.map (·.id) == #[y.id] && f.references == #[x.id, y.id]
  | _ => false
#guard match planLogical (.scope comprehension #[x]
    (.group .alternatives "One holds" #[p, q])) with
  | .scope _ _ _ "" (.group .alternatives "One holds" children) _ false => children.size == 2
  | _ => false

-- Planning and decoding keep the original semantic kind and binder identities.
private def document : Document := {title := "Scope grammar", blocks := #[.declaration {
  id := "ScopeGrammar.set", title := "Set", kind := .definition,
  body := .formula {tex := "raw set"}, definition := some {
    lhs := {tex := "S"}, body := .formula {tex := "raw set"}, presentation := some alternating} }]}
#guard (validateLogical alternating).isOk
#guard (validatePlannedDocument (plan document)).isOk
#guard (decodePlan (plan document).toJson).isOk

private def quantifiedDocument : Document := {
  title := "Short quantified introduction", blocks := #[.declaration {
    id := "ScopeGrammar.quantified", title := "Quantified list", kind := .theorem,
    body := quantifiedList }] }
#guard (validatePlannedDocument (plan quantifiedDocument)).isOk
-- Joining is an existing layout choice, not a new logical or wire variant.
#guard #[ (plan quantifiedDocument).toJsonV1, (plan quantifiedDocument).toJsonV2,
    (plan quantifiedDocument).toJsonV3, (plan quantifiedDocument).toJsonV4,
    (plan quantifiedDocument).toJsonV5, (plan quantifiedDocument).toJsonV6 ].all fun packet =>
  (decodePlan packet).isOk

#guard ((plan document).toJson.getObjValAs? Nat "contractVersion").toOption == some 6
#guard !(decodePlan (plan document).toJsonV5).isOk

private def inherited (receiver : Option Formula := none) : Document := {
  title := "Parent receiver", blocks := #[.declaration {
    id := "ScopeGrammar.Child", title := "Child", kind := .structure,
    body := .formula {tex := "Child"},
    fields := #[{
      id := "ScopeGrammar.Child.toParent", binderId := some "field/data",
      name := "toParent", parent := true,
      binding := {tex := "data : Parent", references := #["field/data"]},
      type := .formula {tex := "Parent"}}],
    parents := #[{name := "Parent", type := {tex := "Parent"}, receiver}] }] }

private def withoutReceiver := plan (inherited none)
private def withReceiver := plan (inherited (some {tex := "data", references := #["field/data"]}))

private def omitsReceiver (packet : Json) : Bool := (do
  let blocks ← packet.getObjValAs? (Array Json) "blocks"
  let declaration ← blocks[0]!.getObjVal? "value"
  let parents ← declaration.getObjValAs? (Array Json) "parents"
  let evidence ← declaration.getObjVal? "logicalEvidence"
  let originalParents ← evidence.getObjValAs? (Array Json) "parents"
  unless (parents[0]!.getObjVal? "receiver").toOption.isNone &&
      (originalParents[0]!.getObjVal? "receiver").toOption.isNone do
    throw "Absent aliases must omit the receiver key"
  pure () : Except String Unit).isOk

-- Ordinary parents keep every previous exact contract; v6 adds no empty keys.
#guard (withoutReceiver.toJson.getObjValAs? Nat "contractVersion").toOption == some 3
#guard #[withoutReceiver.toJsonV1, withoutReceiver.toJsonV2, withoutReceiver.toJsonV3,
    withoutReceiver.toJsonV4, withoutReceiver.toJsonV5, withoutReceiver.toJsonV6].all fun packet =>
  omitsReceiver packet && (decodePlan packet).isOk
#guard (withReceiver.toJson.getObjValAs? Nat "contractVersion").toOption == some 6
#guard (decodePlan withReceiver.toJson).isOk
#guard !omitsReceiver withReceiver.toJson
#guard #[withReceiver.toJsonV1, withReceiver.toJsonV2, withReceiver.toJsonV3,
    withReceiver.toJsonV4, withReceiver.toJsonV5].all omitsReceiver

private def selected := (plan document).blocks.flatMap PlannedBlock.declarations
private def ordinary := withoutReceiver.blocks.flatMap PlannedBlock.declarations
#guard (PlannedBlock.attachedDeclarations ordinary[0]!
  #[{caption := "Selected set", declaration := selected[0]!}]).contractVersion == 6
#guard (PlannedBlock.section "nested" "Nested" 1 (plan document).blocks).contractVersion == 6

end ScopeGrammar
