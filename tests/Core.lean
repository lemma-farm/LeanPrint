import LeanPrint.Core.Plan
import LeanPrint.Core.Validate
import LeanPrint.Core.Decode

open Lean LeanPrint.Core

private def natType : Formula := { tex := "\\mathbb{N}" }
private def binder (id name : String) : Binding :=
  { id, name, type := natType, display := {tex := name ++ " : \\mathbb{N}", references := #[id]} }
private def outer := binder "decl/outer" "x"
private def inner := binder "decl/inner" "x"
private def equality : Formula := { tex := "x = x", references := #[outer.id, inner.id] }

/- Equal displayed names do not collapse distinct scoped identities. -/
private def shadowing : Logical := .scope {kind := .universal} #[outer]
  (.scope {kind := .universal} #[inner] (.formula equality))
#guard (validateLogical shadowing).isOk
#guard (validateLogical (.formula equality)).toOption.isNone
#guard (validateLogical (.scope {kind := .universal} #[outer, outer] (.formula natType))).toOption.isNone

/- An existential's scope cannot leak into an adjacent conjunction branch. -/
#guard (validateLogical (.group .sequence "All of" #[
  .scope {kind := .existential} #[outer] (.formula {tex := "P(x)", references := #[outer.id]}),
  .formula {tex := "Q(x)", references := #[outer.id]}])).toOption.isNone

/- Forward references in dependent binder types are rejected. -/
private def premature : Binding := { outer with type := {tex := "T(y)", references := #[inner.id]} }
#guard (validateBindings #[premature, inner]).toOption.isNone

/- Source positions are UTF-8 bytes, not character counts. -/
#guard (validateSource {file := "A.lean", startByte := 10, endByte := 12, text := "α"}).isOk
#guard (validateSource {file := "A.lean", startByte := 10, endByte := 11, text := "α"}).toOption.isNone

private def existsPlan := planLogical (.scope {kind := .existential} #[outer]
  (.formula {tex := "P(x)", references := #[outer.id]}))
#guard match existsPlan with
  | .scope label false _ continuation _ true false =>
    label == "There exists" && continuation == "such that"
  | _ => false

/- Consecutive universals flow together while preserving binder order and
stopping before an existential or an assumption. -/
private def third := binder "decl/third" "z"
private def universalChain (tail : Logical) : Logical :=
  .scope {kind := .universal} #[outer]
    (.scope {kind := .universal} #[inner]
      (.scope {kind := .universal} #[third] tail))
#guard match planLogical (universalChain (.formula natType)) with
  | .scope _ false bs₁ _ (.scope _ false bs₂ _ (.scope _ false bs₃ _ _ _ false) _ true) _ true =>
    bs₁[0]!.id == outer.id && bs₂[0]!.id == inner.id && bs₃[0]!.id == third.id
  | _ => false
#guard match planLogical (.scope {kind := .universal} #[outer]
    (.scope {kind := .existential} #[inner]
      (.scope {kind := .universal} #[third] (.formula natType)))) with
  | .scope _ _ _ _ _ _ false => true
  | _ => false
#guard match planLogical (.scope {kind := .universal} #[outer]
    (.assumption {kind := .assumption, label := "If"} #[] #[.formula natType]
      (.scope {kind := .universal} #[inner] (.formula natType)))) with
  | .scope _ _ _ _ _ _ false => true
  | _ => false
#guard match planLogical (.scope {kind := .universal} #[outer]
    (.letBindings #[inner] (.scope {kind := .universal} #[third] (.formula natType)))) with
  | .scope _ _ _ _ _ _ false => true
  | _ => false
#guard match planLogical (.scope {kind := .universal} #[outer]
    (.group .sequence "" #[.scope {kind := .universal} #[inner] (.formula natType),
      .formula natType])) with
  | .scope _ _ _ _ _ _ false => true
  | _ => false

private def existsGroup := planLogical (.scope {kind := .existential} #[outer, inner]
  (.group .sequence "All of" #[.formula natType, .formula natType]))
#guard match existsGroup with
  | .scope label false _ continuation (.group .sequence "" _) false false =>
    label == "There exist" && continuation == "such that all of"
  | _ => false

/- A migrated complete introduction must not gain a duplicate continuation. -/
/- Archived exports can retain the child heading after recording its exact
continuation; its two mathematical children stay in the same sequence. -/
#guard match planLogical (.scope
    {kind := .existential, continuation := "such that the following hold",
      inferContinuation := false}
    #[outer] (.group .sequence "The following hold" #[.formula natType, .formula natType])) with
  | .scope _ _ _ "such that the following hold" (.group .sequence "" children) _ _ =>
    children.size == 2
  | _ => false
/- A distinct author-supplied heading must remain visible. -/
#guard match planLogical (.scope
    {kind := .existential, continuation := "such that", inferContinuation := false}
    #[outer] (.group .sequence "Additional conditions" #[.formula natType, .formula natType])) with
  | .scope _ _ _ "such that" (.group .sequence "Additional conditions" _) _ _ => true
  | _ => false

#guard match planLogical (.scope {kind := .existential, inferContinuation := false}
    #[outer] (.formula natType)) with
  | .scope _ _ _ continuation _ _ _ => continuation.isEmpty
  | _ => false

/- Formula evidence survives planning without becoming a literal source claim. -/
private def fallback : Formula := {
  tex := "\\LeanCode{f x}", leanFallback := some "f x",
  provenance := .elaborated "Demo.f" "f x", evidence := some (Json.mkObj [("kind", toJson "app")]) }
#guard match planLogical (.formula fallback) with
  | .formula f => f.leanFallback == some "f x" && f.source.isNone
  | _ => false

private def sample : Document := {
  title := "Shared planner sample"
  blocks := #[.section "scope" "Scopes" 1 #[.declaration {
    id := "Demo.shadowing", title := "Shadowing", kind := .theorem, body := shadowing }]] }
#guard (validate sample).isOk
#guard ((fromJson? (toJson sample) : Except String Document).map (·.title)).toOption == some sample.title
#guard ((plan sample).toJson.getObjValAs? Nat "schema").toOption == some 3

/- A proof-valued let remains visible when a later formula refers to it. -/
private def proofBinder : Binding := {
  id := "h", name := "h", kind := .hypothesis,
  type := {tex := "P"}, display := {tex := "h", references := #["h"]}, value := some {tex := "proof"} }
#guard match planLogical (.letBindings #[proofBinder] (.formula {tex := "f(h)", references := #["h"]})) with
  | .letBindings "Let" bindings _ => bindings.size == 1 && bindings[0]!.tex == "h := proof"
  | _ => false

/- Dependent record fields bind their local identity in declaration order. -/
private def dependentRecord : LeanPrint.Core.Declaration := {
  id := "VectorBundle", title := "Vector bundle", kind := .structure,
  body := .formula {tex := "VectorBundle"}, fields := #[
    {id := "VectorBundle.n", binderId := some "field/n", name := "n",
      binding := {tex := "n : N", references := #["field/n"]}, type := .formula natType},
    {id := "VectorBundle.v", binderId := some "field/v", name := "v",
      binding := {tex := "v : Fin n", references := #["field/v", "field/n"]},
      type := .formula {tex := "Fin n", references := #["field/n"]}}] }
#guard (validateDeclaration dependentRecord).isOk
#guard (validateDeclaration {dependentRecord with fields := dependentRecord.fields.reverse}).toOption.isNone

/- Context wording is selected by policy once, with adjacent groups preserved. -/
private def contextPlan := planDeclaration {dependentRecord with context := #[outer, proofBinder]}
  {parameterLabel := "Given", hypothesisLabel := "Assuming"}
#guard contextPlan.contextRows.map (·.label) == #["Given", "Assuming"]
#guard contextPlan.fieldsLabel == "Contains the fields"

/- Non-propositional equations are built beneath let scopes in the shared plan. -/
private def definitionPlan := planDeclaration {
  id := "f", title := "f", kind := .definition, body := .formula natType,
  definition := some {
    lhs := {tex := "f"}
    body := .letBindings #[{outer with value := some {tex := "0"}}]
      (.formula {tex := "x", references := #[outer.id]})} }
#guard match definitionPlan.displayBody with
  | .letBindings _ _ (.formula f) => f.tex == "f := x"
  | _ => false

/- A supplied structural presentation wins independently of the result sort.
The raw mathematical value stays available as evidence, not a competing display. -/
private def setPresentation : Logical := .scope {kind := .custom, label := "Consists of", inferContinuation := false}
  #[outer] (.group .sequence "Satisfying" #[
    .formula {tex := "P(x)", references := #[outer.id]},
    .formula {tex := "Q(x)", references := #[outer.id]}])
private def presentedDefinition (isProp : Bool) (presentation : Option Logical) : LeanPrint.Core.Declaration := {
  id := "Demo.presented", title := "Presented definition", kind := .definition,
  body := .formula {tex := "raw value"}, definition := some {
    lhs := {tex := "S"}, body := .formula {tex := "raw value"}, presentation, isProp} }
private def presentedPlan := planDeclaration (presentedDefinition false (some setPresentation))
#guard match presentedPlan.displayBody with
  | .scope "Consists of" false bindings _ (.group .sequence "Satisfying" children) _ _ =>
    bindings.size == 1 && bindings[0]!.id == outer.id && children.size == 2
  | _ => false
#guard presentedPlan.equation.isNone
#guard match presentedPlan.body with | .formula f => f.tex == "raw value" | _ => false
#guard match (planDeclaration (presentedDefinition true (some setPresentation))).displayBody with
  | .scope "Consists of" .. => true | _ => false
#guard match (planDeclaration (presentedDefinition false (some (.formula {tex := "chosen"})))).displayBody with
  | .formula f => f.tex == "chosen" && f.equation.isNone | _ => false
#guard (planDeclaration (presentedDefinition false (some (.formula {tex := "chosen"})))).equation.isNone
#guard match (planDeclaration (presentedDefinition false none)).displayBody with
  | .formula f => f.equation.any (fun e => e.lhs.tex == "S" && e.rhs.tex == "raw value")
  | _ => false
#guard match (planDeclaration (presentedDefinition true none)).displayBody with
  | .formula f => f.tex == "raw value" && f.equation.isNone | _ => false
#guard (decodePlan (plan {title := "Presented", blocks := #[
  .declaration (presentedDefinition false (some setPresentation))]}).toJson).isOk

/- Mathematical TeX must never be concatenated into generated Lean fallback. -/
private def mixedDefinition : LeanPrint.Core.Declaration := {
  id := "Demo.mixed", title := "Mixed equation", kind := .definition,
  body := .formula fallback, definition := some {
    lhs := {tex := "\\operatorname{f}"}, body := .formula fallback} }
#guard match (planDeclaration mixedDefinition).displayBody with
  | .formula f => f.leanFallback.isNone && f.equation.any (fun e =>
      e.lhs.tex == "\\operatorname{f}" && e.rhs.leanFallback == some "f x")
  | _ => false
#guard match (planDeclaration mixedDefinition).displayBody with
  | .formula f => (validateFormula f).isOk
  | _ => false

/- Repeated glyphs and nested annotations preserve different navigation targets. -/
private def navigation : Formula := {
  tex := "f(x)+x", fragments := #[
    .reference {id := "102", declaration := some "Demo.f"} #[
      .text "f(", .reference {id := "120"} #[.text "x"], .text ")"],
    .text "+", .reference {id := "121"} #[.text "x"]] }
#guard (validateFormula navigation).isOk
#guard (validateFormula {navigation with tex := "f(y)+x"}).toOption.isNone
#guard (validateFormula {tex := "x", fragments := #[.reference {id := "bad{}"} #[.text "x"]]}).toOption.isNone
#guard (validateFormula {tex := "x", fragments := #[.reference {id := "0", bindingId := some "x"} #[.text "x"]]} #["x"]).isOk
#guard (validateFormula {tex := "x", fragments := #[.reference {id := "0", bindingId := some ""} #[.text "x"]]}).toOption.isNone
#guard ((fromJson? (toJson navigation) : Except String Formula).map (·.tex)).toOption == some "f(x)+x"
private def navigationBoundary : Formula := {
  tex := "f(1)", fragments := #[.reference {id := "102", occurrence := some 7} #[
    .text "f(", .group #[.text "1"], .text ")"]] }
#guard (validateFormula navigationBoundary).isOk
#guard match (fromJson? (toJson navigationBoundary) : Except String Formula).toOption with
  | some {fragments := #[.reference target #[_, .group #[.text "1"], _]], ..} => target.occurrence == some 7
  | _ => false

/- Repeated inclusions retain declaration identity but have distinct occurrences. -/
private def repeated : Document := {title := "Repeated", blocks := #[
  .inclusion "first" #[.declaration mixedDefinition],
  .inclusion "second" #[.declaration mixedDefinition]]}
private def repeatedPlan := plan repeated
#guard (validateOccurrences repeatedPlan).isOk
#guard let ds := repeatedPlan.blocks.flatMap PlannedBlock.declarations
  ds.size == 2 && ds[0]!.original.id == ds[1]!.original.id && ds[0]!.occurrenceKey != ds[1]!.occurrenceKey
#guard (validateOccurrences {repeatedPlan with blocks := #[
  .declaration (planDeclaration mixedDefinition), .declaration (planDeclaration mixedDefinition)]}).toOption.isNone

/- Coverage intent is supplied explicitly, and every selected item is accounted for. -/
private def coverageDocument : Document := {
  title := "Coverage"
  blocks := #[
    .declaration {mixedDefinition with selectionKey := "selection/fallback"},
    .declaration {dependentRecord with selectionKey := "selection/rendered"}]
  selections := some #[
    {key := "selection/fallback", declarationId := some "Demo.mixed"},
    {key := "selection/rendered", declarationId := some "VectorBundle"},
    {key := "selection/unavailable", declarationId := some "Missing.decl", disposition := .unavailable,
      reason := some "The selected declaration was unavailable in the captured environment"},
    {key := "selection/omitted", disposition := .omitted, reason := some "Explicitly excluded by author"}] }
private def coveragePlan := plan coverageDocument
#guard (validateCoverage coveragePlan.coverage).isOk
#guard coveragePlan.coverage.accountingComplete
#guard coveragePlan.coverage.selected.size == 4 && coveragePlan.coverage.rendered.size == 1 &&
  coveragePlan.coverage.fallback.size == 1 && coveragePlan.coverage.unavailable.size == 1 &&
  coveragePlan.coverage.omitted.size == 1
#guard coveragePlan.diagnostics.any (fun d => d.code == "presentation.fallback" &&
  d.selectionKey == some "selection/fallback")
#guard !(plan sample).coverage.selectionKnown && !(plan sample).coverage.accountingComplete
#guard (validateCoverage {coveragePlan.coverage with rendered := #[]}).toOption.isNone
#guard (validateCoverage {coveragePlan.coverage with selected := coveragePlan.coverage.selected.push {key := "selection/lost", declarationId := some "Unaccounted"}}).toOption.isNone
#guard (validateCoverage {coveragePlan.coverage with unavailable := #[]}).toOption.isNone

/- Missing source is explicitly unknown unless ingress knows an absence cause. -/
private def unavailableSource := planDeclaration {mixedDefinition with
  owner := some {moduleName := "Original.Module", declaration := some "Demo.mixed"}
  sourceAbsence := .unavailable "The owner source file was not distributed" }
#guard ((unavailableSource.toJson.getObjVal? "sourceMetadata").bind
  (·.getObjValAs? String "availability")).toOption == some "unavailable"
#guard (((planDeclaration mixedDefinition).toJson.getObjVal? "sourceMetadata").bind
  (·.getObjValAs? String "availability")).toOption == some "unknown"
#guard (validateDeclaration {mixedDefinition with sourceAbsence := .unknown ""}).toOption.isNone

/- Canonical schema-3 round trips preserve the chosen plan, not just its evidence. -/
#guard (decodePlan coveragePlan.toJson).isOk
#guard (decodePlan repeatedPlan.toJson).isOk
#guard (decodePlan (plan sample).toJson).isOk
#guard ((fromJson? coveragePlan.toJson : Except String PlannedDocument).map
  (fun decoded => equivalentJson decoded.toJson coveragePlan.toJson)).toOption == some true
#guard (decodePlan (coveragePlan.toJson.setObjVal! "schema" (toJson (2 : Nat)))).toOption.isNone
#guard (decodePlan (coveragePlan.toJson.setObjVal! "contractVersion" (toJson (4 : Nat)))).toOption.isNone

private partial def removeKey (key : String) : Json → Json
  | .obj fields => Json.mkObj (fields.toList.filterMap fun (name, value) =>
      if key == name then none else some (name, removeKey key value))
  | .arr values => .arr (values.map (removeKey key))
  | value => value
#guard (decodePlan (removeKey "compactBody" (plan sample).toJson)).toOption.isNone
#guard (decodePlan (removeKey "assumptions" (plan sample).toJson)).toOption.isNone
#guard (decodePlan (removeKey "sourceMetadata" coveragePlan.toJson)).toOption.isNone
#guard (decodePlan (removeKey "contractVersion" coveragePlan.toJson)).toOption.isNone

private def falseCounts : Json := coveragePlan.toJson.setObjVal! "coverage"
  ((toJson coveragePlan.coverage).setObjVal! "counts" (Json.mkObj [
    ("selected", toJson (999 : Nat)), ("rendered", toJson (1 : Nat)),
    ("fallback", toJson (1 : Nat)), ("unavailable", toJson (1 : Nat)), ("omitted", toJson (1 : Nat))]))
#guard (decodePlan falseCounts).toOption.isNone

/- A legal custom planned label survives decoding without calling the planner. -/
private def customPlanned : PlannedDocument := Id.run do
  let base := plan sample
  let decl := (base.blocks.flatMap PlannedBlock.declarations)[0]!
  let chosen := match decl.displayBody with
    | .scope _ assumptions bindings continuation body compact joined =>
      PlannedLogical.scope "For each chosen element" assumptions bindings continuation body compact joined
    | other => other
  return {base with blocks := #[.declaration {decl with displayBody := chosen}]}
#guard (decodePlan customPlanned.toJson).isOk

/- Quantified premises remain inside implication, with their binders scoped locally. -/
private def premiseProof : Binding := {
  id := "proof/premise", name := "h", kind := .hypothesis
  type := {tex := "RAW quantified summary"}, display := {tex := "h"} }
private def structuredPremise : Logical := .scope {kind := .universal} #[outer]
  (.scope {kind := .existential} #[inner]
    (.formula {tex := "0 < x < d", references := #[outer.id, inner.id]}))
private def assumptionTree (body : Logical := .formula {tex := "Q"}) : Logical :=
  .assumption {kind := .assumption, label := "If", continuation := "then"}
    #[premiseProof] #[structuredPremise] body
#guard (validateLogical (assumptionTree)).isOk
#guard (validateLogical (assumptionTree (.formula {tex := "h", references := #[premiseProof.id]}))).isOk
#guard (validateLogical (assumptionTree (.formula {tex := "x", references := #[outer.id]}))).toOption.isNone
#guard (validateLogical (.assumption {kind := .assumption} #[premiseProof] #[] (.formula natType))).toOption.isNone
#guard (validateLogical (.assumption {kind := .universal} #[premiseProof] #[structuredPremise] (.formula natType))).toOption.isNone
#guard match planLogical (assumptionTree) with
  | .assumption "If" _ #[.scope "For every" false _ _
      (.scope "There exists" false _ _ (.formula f) _ _) _ _] "then" (.formula q) =>
    f.tex == "0 < x < d" && q.tex == "Q"
  | _ => false
private def assumptionDocument : Document := {
  title := "Structured assumption"
  blocks := #[.declaration {
    id := "Demo.assumption", title := "Premise", kind := .theorem,
    body := assumptionTree}] }
#guard (decodePlan (plan assumptionDocument).toJson).isOk

/- Fragment fallback stays compositional, including inside an incomplete TeX command. -/
private def fractionalFallback : Formula := {
  tex := "\\frac{\\texttt{mystery x}}{2}"
  fragments := #[.text "\\frac{", .group #[.fallback "\\texttt{mystery x}" "mystery x"], .text "}{2}"] }
#guard (validateFormula fractionalFallback).isOk
#guard fractionalFallback.leanFallback.isNone && fractionalFallback.source.isNone
#guard (validateFormula {fractionalFallback with tex := "changed"}).toOption.isNone
#guard (validateFragment (.fallback "\\texttt{}" "")).toOption.isNone
private def fractionalDocument : Document := {
  title := "Partial fallback", blocks := #[.declaration {
    id := "Demo.fractional", title := "Fractional fallback", kind := .theorem,
    body := .formula fractionalFallback }] }
#guard (plan fractionalDocument).coverage.fallback.size == 1
#guard (decodePlan (plan fractionalDocument).toJson).isOk

/- Hosts can embed chosen blocks without losing their labels, identities or
fallback accounting. Assembly does not invent a complete selection inventory. -/
private def assembledPanel : PlannedDocument := PlannedDocument.ofBlocks "Host panel"
  (customPlanned.blocks ++ (plan fractionalDocument).blocks)
#guard (decodePlan assembledPanel.toJson).isOk
#guard assembledPanel.coverage.rendered.size == 1 && assembledPanel.coverage.fallback.size == 1
#guard !assembledPanel.coverage.selectionKnown && !assembledPanel.coverage.accountingComplete
#guard (assembledPanel.blocks[0]!).toJson == (customPlanned.blocks[0]!).toJson
#guard (assembledPanel.blocks[1]!).toJson == ((plan fractionalDocument).blocks[0]!).toJson
#guard (validatePlannedDocument (PlannedDocument.ofBlocks "Repeated block"
  (customPlanned.blocks ++ customPlanned.blocks))).toOption.isNone

private def fallbackPremiseDocument : Document := {assumptionDocument with blocks := #[.declaration {
  id := "Demo.premiseFallback", title := "Premise fallback", kind := .theorem,
  body := .assumption {kind := .assumption} #[premiseProof] #[.formula fractionalFallback] (.formula natType) }]}
#guard (plan fallbackPremiseDocument).coverage.fallback.size == 1
#guard (decodePlan (plan fallbackPremiseDocument).toJson).isOk

/- A pattern introduces its receiver and actual component identities together. -/
private def patternBinding : Binding := {outer with sources := #[
  Json.mkObj [("id", toJson outer.id)], Json.mkObj [("id", toJson inner.id)]]}
#guard (validateBindings #[patternBinding]).toOption == some #[outer.id, inner.id]
#guard (validateLogical (.scope {kind := .universal} #[patternBinding] (.formula equality))).isOk
#guard (validateBindings #[patternBinding] #[inner.id]).toOption.isNone
#guard (validateBindings #[patternBinding, inner]).toOption.isNone

/- Parent receivers belong to the original constructor telescope; inherited
projection presentations may depend on that receiver. -/
private def inheritedRecord : LeanPrint.Core.Declaration := {
  id := "Demo.Inherited", title := "Inherited", kind := .structure
  body := .formula {tex := "Inherited"}
  fields := #[
    {id := "Demo.Inherited.toParent", binderId := some "receiver", name := "toParent", parent := true,
      binding := {tex := "p : Parent", references := #["receiver"]}, type := .formula {tex := "Parent"}},
    {id := "Demo.Inherited.own", binderId := some "own", name := "own",
      binding := {tex := "v : T(p)", references := #["receiver", "own"]},
      type := .formula {tex := "T(p)", references := #["receiver"]}}]
  parents := #[{name := "Parent", type := {tex := "Parent"}, fields := #[{
    id := "Parent.projected", name := "projected", isProp := true,
    binding := {tex := "P(p)", references := #["receiver"]},
    type := .formula {tex := "P(p)", references := #["receiver"]}}]}] }
#guard (validateDeclaration inheritedRecord).isOk
#guard (validateDeclaration {inheritedRecord with fields := inheritedRecord.fields.reverse}).toOption.isNone
#guard (validateDeclaration {inheritedRecord with fields := #[]}).toOption.isNone
#guard (decodePlan (plan {title := "Inherited", blocks := #[.declaration inheritedRecord]}).toJson).isOk

/- Version 2 stores one authoritative tree; version 1 remains a strict reader. -/
#guard (coveragePlan.toJson.getObjVal? "declarations").toOption.isNone
#guard (coveragePlan.toJson.getObjValAs? Nat "contractVersion").toOption == some 3
#guard (decodePlan coveragePlan.toJsonV2).isOk
#guard (decodePlan coveragePlan.toJsonV1).isOk
#guard (decodePlan ((plan sample).toJsonV1)).isOk
#guard (decodePlan (coveragePlan.toJsonV1.setObjVal! "declarations" (toJson (#[] : Array Json)))).toOption.isNone
#guard (decodePlan (coveragePlan.toJson.setObjVal! "declarations" (toJson (#[] : Array Json)))).toOption.isNone
#guard (decodePlan (removeKey "blocks" coveragePlan.toJson)).toOption.isNone
#guard (decodePlan (removeKey "blocks" coveragePlan.toJsonV1)).toOption.isNone
private def navigationDocument : Document := {title := "Navigation keys", blocks := #[.declaration {
  id := "Demo.nav", title := "Navigation", kind := .theorem, body := .formula navigation}]}
private def navigationPlan := plan navigationDocument
#guard (decodePlan navigationPlan.toJsonV1).isOk
#guard (decodePlan navigationPlan.toJson).isOk
private def plannedNavigationJson : Json := ((navigationPlan.blocks.flatMap PlannedBlock.declarations)[0]!).toJson
#guard (((plannedNavigationJson.getObjVal? "body").bind (·.getObjVal? "expr")).bind
  (·.getObjValAs? String "nodeKey")).isOk
#guard ((((plannedNavigationJson.getObjVal? "body").bind (·.getObjVal? "expr")).bind
  (·.getObjVal? "fragments")).map (fun fragments => equivalentJson fragments (toJson navigation.fragments))).toOption == some true
#guard ((decodePlan navigationPlan.toJson).map fun decoded =>
  equivalentJson decoded.toJson navigationPlan.toJson).toOption == some true

#guard ((decodePlan navigationPlan.toJsonV1).map fun decoded =>
  equivalentJson decoded.toJson navigationPlan.toJson).toOption == some true
private def mixedPlanJson := (planDeclaration mixedDefinition).toJson
#guard (((mixedPlanJson.getObjVal? "equation").bind (·.getObjVal? "equation")).bind
  (fun equation => (equation.getObjVal? "lhs").bind (·.getObjValAs? String "nodeKey"))).isOk
#guard (((mixedPlanJson.getObjVal? "equation").bind (·.getObjVal? "equation")).bind
  (fun equation => (equation.getObjVal? "rhs").bind (·.getObjValAs? String "nodeKey"))).isOk

/- Empty mathematical leaves cannot silently survive the canonical plan boundary. -/
#guard (validateFormulaPresentation {tex := ""}).toOption.isNone
#guard (validateFormulaPresentation {tex := " \n\t"}).toOption.isNone
#guard (validateFormulaPresentation {tex := "x", leanFallback := some " \n"}).toOption.isNone
#guard (validateFormulaPresentation {tex := "", leanFallback := some "fun x => x"}).isOk
#guard (validateFormulaPresentation {tex := "f := ", equation := some {
  lhs := {tex := "f"}, rhs := {tex := ""}}}).toOption.isNone
#guard (validateFormulaPresentation {tex := " := x", equation := some {
  lhs := {tex := ""}, rhs := {tex := "x"}}}).toOption.isNone
private def blankFormulaDocument : Document := {title := "No silent omission", blocks := #[
  .declaration {
    id := "Demo.blank", title := "Blank RHS", kind := .definition,
    body := .letBindings #[outer] (.formula {tex := ""}),
    definition := some {lhs := {tex := "f"}, body := .letBindings #[outer] (.formula {tex := ""})}}]}
#guard (validatePlannedDocument (plan blankFormulaDocument)).toOption.isNone
#guard (decodePlan (plan blankFormulaDocument).toJson).toOption.isNone
#guard (decodePlan (plan blankFormulaDocument).toJsonV1).toOption.isNone
private def literalWithEmptyMetadata : Document := {title := "Literal", blocks := #[
  .declaration {
    id := "Demo.literal", title := "Literal", kind := .literal,
    body := .formula {tex := ""}, source := some {file := "Empty.lean", startByte := 0, endByte := 0, text := ""}}]}
#guard (validatePlannedDocument (plan literalWithEmptyMetadata)).isOk
#guard (decodePlan (plan literalWithEmptyMetadata).toJson).isOk

/- Literal bodies are metadata, but their optional signatures are displayed. -/
private def literalSignatureDocument (signature : Formula) : Document := {
  literalWithEmptyMetadata with blocks := literalWithEmptyMetadata.blocks.map fun block =>
    match block with
    | .declaration decl => .declaration {decl with signature := some signature}
    | other => other }
#guard (validatePlannedDocument (plan (literalSignatureDocument {tex := ""}))).toOption.isNone
#guard (decodePlan (plan (literalSignatureDocument {tex := " \n"})).toJson).toOption.isNone
#guard (decodePlan (plan (literalSignatureDocument {tex := ""})).toJsonV1).toOption.isNone
#guard (decodePlan (plan (literalSignatureDocument {tex := "D"})).toJson).isOk
#guard (plan (literalSignatureDocument {tex := "", leanFallback := some "Nat"})).coverage.fallback.size == 1
#guard (decodePlan (plan (literalSignatureDocument {tex := "", leanFallback := some "Nat"})).toJson).isOk

/- Proof-valued quantifier witnesses retain their supplied names and identities. -/
private def witness : Binding := {
  id := "proof/witness", name := "hc", kind := .hypothesis,
  type := {tex := "P(c)", references := #[outer.id]},
  display := {tex := "hc : P(c)", references := #[outer.id, "proof/witness"]} }
private def witnessedBody : Logical := .formula {tex := "F(c,hc)", references := #[outer.id, witness.id]}
private def witnessed : Logical := .scope {kind := .existential} #[outer, witness] witnessedBody
#guard (validateLogical witnessed).isOk
#guard match planLogical witnessed with
  | .scope _ false bindings _ (.formula f) _ _ =>
    bindings[1]!.tex == witness.display.tex && bindings[1]!.tex != witness.type.tex &&
    bindings[1]!.id == witness.id && bindings[1]!.isProp && bindings[1]!.role == "hypothesis" &&
    f.references.contains witness.id
  | _ => false
#guard (validateLogical (.scope {kind := .existential} #[outer] witnessedBody)).toOption.isNone
private def dependentWitness : Binding := {inner with
  type := {tex := "T(hc)", references := #[witness.id]},
  display := {tex := "v : T(hc)", references := #[witness.id, inner.id]} }
#guard (validateLogical (.scope {kind := .universal} #[outer, witness, dependentWitness]
  (.formula {tex := "Q(v)", references := #[inner.id]}))).isOk
#guard match planLogical (.scope {kind := .universal} #[outer, witness, dependentWitness] witnessedBody) with
  | .scope _ false bindings _ _ _ _ => bindings[1]!.formula.tex == witness.display.tex
  | _ => false
#guard match planLogical (.scope {kind := .assumption} #[witness] witnessedBody) with
  | .scope _ true bindings _ _ _ _ => bindings[0]!.tex == witness.type.tex && bindings[0]!.role == "hypothesis"
  | _ => false
private def witnessedDocument : Document := {title := "Named witnesses", blocks := #[.declaration {
  id := "Demo.witnessed", title := "Named witnesses", kind := .theorem, body := witnessed}]}
#guard (decodePlan (plan witnessedDocument).toJson).isOk

/- Editorial choices are planned once, while source metadata remains intact. -/
private def documentedRecord : LeanPrint.Core.Declaration := {
  id := "Demo.Documented", title := "Documented", kind := .structure,
  body := .formula natType,
  fields := #[
    { id := "Demo.Documented.value", name := "value", doc := "Source field documentation",
      binding := natType, type := .formula natType },
    { id := "Demo.Documented.property", name := "property", doc := "Proof documentation", isProp := true,
      binding := natType, type := .scope {kind := .universal} #[outer]
        (.formula {tex := "P(x)", references := #[outer.id]}) }] }
private def documentedPlan := planDeclaration documentedRecord
#guard documentedPlan.fields[0]!.presentation.caption == "value"
#guard documentedPlan.fields.all (fun field => field.presentation.description.isEmpty && field.inlineCandidate)
#guard documentedPlan.fields[0]!.original.doc == "Source field documentation"
#guard (planDeclaration documentedRecord {fieldDescriptions := .display}).fields[0]!.presentation.description ==
  "Source field documentation"
#guard (planDeclaration documentedRecord {fieldDescriptions := .display}).fields.all (·.inlineCandidate)
#guard (fromJson? (toJson ({fieldDescriptions := .display} : Policy)) : Except String Policy).isOk
private def proseFields := planDeclaration documentedRecord {fieldDescriptions := .preferDescription}
#guard proseFields.fields.all (fun field => field.presentation.caption.isEmpty)
#guard proseFields.fields[0]!.presentation.description == "Source field documentation"
#guard proseFields.fields[1]!.presentation.description == "Proof documentation"
#guard proseFields.fields[0]!.original.name == "value"
#guard (planDeclaration dependentRecord {fieldDescriptions := .preferDescription}).fields[0]!.presentation.caption == "n"
#guard (fromJson? (toJson ({fieldDescriptions := .preferDescription} : Policy)) : Except String Policy).isOk
#guard ((Policy.fromPartialJson (Json.mkObj [("fieldDescriptions", toJson "preferDescription")])).map
  (·.fieldDescriptions)).toOption == some .preferDescription
#guard !(Policy.fromPartialJson (Json.mkObj [("fieldDescription", toJson "display")])).isOk
private def distinctSignature : LeanPrint.Core.Declaration := {
  presentedDefinition true none with signature := some {tex := "metadata signature"} }
private def distinctIntroduction := (planDeclaration distinctSignature).introduction
#guard distinctIntroduction.signature.any (·.tex == "S")
#guard distinctIntroduction.lead.isNone && distinctIntroduction.label == "means:"
#guard (planDeclaration distinctSignature).original.signature.any (·.tex == "metadata signature")
#guard (planDeclaration (presentedDefinition true (some setPresentation))).introduction.label.isEmpty
private def editorialDocument : Document := {title := "Editorial", blocks := #[
  .declaration documentedRecord, .declaration distinctSignature]}
private def editorialPlan := plan editorialDocument
#guard (decodePlan editorialPlan.toJson).isOk
-- The old contracts retain their historical visible choices, not new defaults.
#guard match decodePlan editorialPlan.toJsonV2 with
  | .ok decoded =>
    let declarations := decoded.blocks.flatMap PlannedBlock.declarations
    declarations[0]!.fields[0]!.presentation.description == "Source field documentation" &&
    declarations[1]!.introduction.signature.any (·.tex == "metadata signature") &&
    declarations[1]!.introduction.lead.any (·.tex == "S")
  | .error _ => false
#guard (decodePlan editorialPlan.toJsonV1).isOk
private def changeFirstDeclaration (json : Json) (change : Json → Json) : Json := Id.run do
  let blocks := (json.getObjValAs? (Array Json) "blocks").toOption.getD #[]
  let first := blocks[0]!
  let value := (first.getObjVal? "value").toOption.getD Json.null
  return json.setObjVal! "blocks" (toJson (blocks.set! 0 (first.setObjVal! "value" (change value))))
#guard (decodePlan (changeFirstDeclaration editorialPlan.toJson (removeKey "introduction"))).toOption.isNone
#guard (decodePlan (changeFirstDeclaration editorialPlan.toJson fun declaration =>
  let fields := (declaration.getObjValAs? (Array Json) "fields").toOption.getD #[]
  declaration.setObjVal! "fields" (toJson (fields.set! 0 (removeKey "presentation" fields[0]!))))).toOption.isNone
private def freeIntroduction := {editorialPlan with blocks := #[.declaration {
  documentedPlan with introduction := {signature := some {tex := "unbound", references := #["missing"]}} }]}
#guard (decodePlan freeIntroduction.toJson).toOption.isNone
private def blankIntroduction := {editorialPlan with blocks := #[.declaration {
  documentedPlan with introduction := {signature := some {tex := ""}} }]}
#guard (validatePlannedDocument blankIntroduction).toOption.isNone

/- Absence of authored notation suppresses only the introduction, never the
mathematical definition or its parameters. -/
#guard (planDeclaration (presentedDefinition false none)).introduction.signature.isNone
#guard (planDeclaration (presentedDefinition true none)).introduction.signature.isNone
#guard (planDeclaration (presentedDefinition true none)).introduction.label.isEmpty
#guard match (planDeclaration (presentedDefinition false none)).displayBody with
  | .formula formula => formula.equation.any (fun eq => eq.lhs.tex == "S" && eq.rhs.tex == "raw value")
  | _ => false
#guard match (planDeclaration (presentedDefinition true none)).displayBody with
  | .formula formula => formula.tex == "raw value"
  | _ => false

def main : IO Unit := do
  let document := plan {sample with blocks := sample.blocks ++ #[
  .declaration mixedDefinition] ++ assumptionDocument.blocks ++ fractionalDocument.blocks ++ #[.declaration {
    id := "Demo.navigation", title := "Navigation", kind := .theorem,
    body := .formula navigation }]}
  match decodePlan document.toJson with
  | .error message => throw (IO.userError message)
  | .ok decoded => IO.println decoded.toJson.compress
