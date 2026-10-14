import LeanPrint.Presentation

open Lean Elab Command Term LeanTeX

set_option warn.classDefReducibility false

/- Each pair has the same visible operands but different kernel values. The
   presentation must retain evidence of the selected instance. -/
private noncomputable def innerA : Inner ℝ ℝ := ⟨fun _ _ => 1⟩
private noncomputable def innerB : Inner ℝ ℝ := ⟨fun _ _ => 2⟩
private noncomputable def distA : Dist ℝ := ⟨fun _ _ => 1⟩
private noncomputable def distB : Dist ℝ := ⟨fun _ _ => 2⟩
private noncomputable def normA : Norm ℝ := ⟨fun _ => 1⟩
private noncomputable def normB : Norm ℝ := ⟨fun _ => 2⟩
private noncomputable def addA : HAdd ℝ ℝ ℝ := ⟨fun _ _ => 1⟩
private noncomputable def addB : HAdd ℝ ℝ ℝ := ⟨fun _ _ => 2⟩
private noncomputable def leA : LE ℝ := ⟨fun _ _ => True⟩
private noncomputable def leB : LE ℝ := ⟨fun _ _ => False⟩

private example : @Inner.inner ℝ ℝ innerA (2 : ℝ) (3 : ℝ) = 1 := rfl
private example : @Inner.inner ℝ ℝ innerB (2 : ℝ) (3 : ℝ) = 2 := rfl
private example : @Dist.dist ℝ distA (2 : ℝ) (3 : ℝ) = 1 := rfl
private example : @Dist.dist ℝ distB (2 : ℝ) (3 : ℝ) = 2 := rfl
private example : @Norm.norm ℝ normA (2 : ℝ) = 1 := rfl
private example : @Norm.norm ℝ normB (2 : ℝ) = 2 := rfl
private example : @HAdd.hAdd ℝ ℝ ℝ addA (2 : ℝ) (3 : ℝ) = 1 := rfl
private example : @HAdd.hAdd ℝ ℝ ℝ addB (2 : ℝ) (3 : ℝ) = 2 := rfl
private example : @LE.le ℝ leA (2 : ℝ) (3 : ℝ) = True := rfl
private example : @LE.le ℝ leB (2 : ℝ) (3 : ℝ) = False := rfl

private def presentationTermWithFallback (stx : Syntax) (legacy : Bool) :
    CommandElabM LatexData := liftTermElabM do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  withOptions (·.setBool `LeanTeX.leanFallback legacy) do
    runLatexPP (← instantiateMVars e) {}

private def presentationTerm (stx : Syntax) : CommandElabM LatexData :=
  presentationTermWithFallback stx false

private def renderTerm (stx : Syntax) : CommandElabM String := do
  return (← presentationTerm stx).latex.1

private def contains (s part : String) : Bool := (s.splitOn part).length > 1
private def count (s part : String) : Nat := (s.splitOn part).length - 1

run_cmd do
  let ordinary ← renderTerm (← `(term| inner ℝ (2 : ℝ) (3 : ℝ)))
  unless contains ordinary "\\cdot" && !contains ordinary "\\LeanCode{" do
    throwError "canonical inner product lost ordinary dot notation: {ordinary}"
  let ordinaryNorm ← renderTerm (← `(term| ‖(2 : ℝ)‖))
  unless contains ordinaryNorm "\\lvert" && !contains ordinaryNorm "\\LeanCode{" do
    throwError "canonical norm lost ordinary bar notation: {ordinaryNorm}"
  let aData ← presentationTerm (← `(term| @Inner.inner ℝ ℝ innerA (2 : ℝ) (3 : ℝ)))
  let bData ← presentationTerm (← `(term| @Inner.inner ℝ ℝ innerB (2 : ℝ) (3 : ℝ)))
  let a := aData.latex.1
  let b := bData.latex.1
  unless a != b && contains a "innerA" && contains b "innerB" &&
      aData.isFallback && bData.isFallback &&
      aData.render.1.fallbackSources.any (contains · "innerA") &&
      bData.render.1.fallbackSources.any (contains · "innerB") do
    throwError "distinct inner products lost instance provenance: {a} / {b}"
  let prefixA ← renderTerm (← `(term| @Inner.inner ℝ ℝ innerA (2 : ℝ)))
  let prefixB ← renderTerm (← `(term| @Inner.inner ℝ ℝ innerB (2 : ℝ)))
  unless prefixA != prefixB && contains prefixA "innerA" && contains prefixB "innerB" do
    throwError "partial inner products collapsed: {prefixA} / {prefixB}"
  let bareA ← renderTerm (← `(term| @Inner.inner ℝ ℝ innerA))
  let bareB ← renderTerm (← `(term| @Inner.inner ℝ ℝ innerB))
  unless bareA != bareB && contains bareA "innerA" && contains bareB "innerB" do
    throwError "bare inner products collapsed: {bareA} / {bareB}"
  let a ← renderTerm (← `(term| @Dist.dist ℝ distA (2 : ℝ) (3 : ℝ)))
  let b ← renderTerm (← `(term| @Dist.dist ℝ distB (2 : ℝ) (3 : ℝ)))
  unless a != b && contains a "distA" && contains b "distB" do
    throwError "distinct distances collapsed: {a} / {b}"
  let a ← renderTerm (← `(term| @Norm.norm ℝ normA (2 : ℝ)))
  let b ← renderTerm (← `(term| @Norm.norm ℝ normB (2 : ℝ)))
  unless a != b && contains a "normA" && contains b "normB" do
    throwError "distinct norms collapsed: {a} / {b}"
  let a ← renderTerm (← `(term| @Norm.norm ℝ normA))
  let b ← renderTerm (← `(term| @Norm.norm ℝ normB))
  unless a != b && contains a "normA" && contains b "normB" do
    throwError "partial norms collapsed: {a} / {b}"
  let a ← renderTerm (← `(term| @HAdd.hAdd ℝ ℝ ℝ addA (2 : ℝ) (3 : ℝ)))
  let b ← renderTerm (← `(term| @HAdd.hAdd ℝ ℝ ℝ addB (2 : ℝ) (3 : ℝ)))
  unless a != b && contains a "addA" && contains b "addB" do
    throwError "distinct additions collapsed: {a} / {b}"
  let a ← renderTerm (← `(term| @HAdd.hAdd ℝ ℝ ℝ addA (2 : ℝ)))
  let b ← renderTerm (← `(term| @HAdd.hAdd ℝ ℝ ℝ addB (2 : ℝ)))
  unless a != b && contains a "addA" && contains b "addB" do
    throwError "partial additions collapsed: {a} / {b}"
  for legacy in [false, true] do
    let aData ← presentationTermWithFallback
      (← `(term| (@HAdd.hAdd ℝ ℝ ℝ addA (2 : ℝ) (3 : ℝ)) * (4 : ℝ))) legacy
    let bData ← presentationTermWithFallback
      (← `(term| (@HAdd.hAdd ℝ ℝ ℝ addB (2 : ℝ) (3 : ℝ)) * (4 : ℝ))) legacy
    let a := aData.latex.1
    let b := bData.latex.1
    unless a != b && contains a "addA" && contains b "addB" &&
        aData.isFallback && bData.isFallback do
      throwError "nested additions collapsed with legacy fallback {legacy}: {a} / {b}"
  let a ← renderTerm (← `(term| @LE.le ℝ leA (2 : ℝ) (3 : ℝ)))
  let b ← renderTerm (← `(term| @LE.le ℝ leB (2 : ℝ) (3 : ℝ)))
  unless a != b && contains a "leA" && contains b "leB" do
    throwError "distinct orders collapsed: {a} / {b}"
  let localNorm ← renderTerm (← `(term| fun [n : Norm ℝ] => @Norm.norm ℝ n (2 : ℝ)))
  unless contains localNorm "\\LeanCode{n}" do
    throwError "local concrete Real norm lost dictionary: {localNorm}"
  let localInner ← renderTerm
    (← `(term| fun [i : Inner ℝ ℝ] => @Inner.inner ℝ ℝ i (2 : ℝ) (3 : ℝ)))
  unless contains localInner "\\LeanCode{i}" do
    throwError "local concrete Real inner product lost dictionary: {localInner}"
  let genericNorm ← renderTerm
    (← `(term| fun {α : Type} [n : Norm α] (x : α) => @Norm.norm α n x))
  if contains genericNorm "\\LeanCode{n}" then
    throwError "generic contextual norm was unnecessarily qualified: {genericNorm}"

/- A section-local instance is a closed constant, not a free variable. The
   selected dictionary must still remain visible exactly once. -/
section LocalRealNorm
noncomputable local instance customRealNorm : Norm ℝ := normA
run_cmd do
  let full ← renderTerm (← `(term| ‖(2 : ℝ)‖))
  let partialRendered ← renderTerm (← `(term| @Norm.norm ℝ customRealNorm))
  unless contains full "customRealNorm" && count full "\\LeanCode{" == 1 &&
      contains partialRendered "customRealNorm" && count partialRendered "\\LeanCode{" == 1 do
    throwError "local closed Real norm lost or duplicated its dictionary: {full} / {partialRendered}"
end LocalRealNorm

section LocalRealInner
noncomputable local instance customRealInner : Inner ℝ ℝ := innerA
run_cmd do
  let full ← renderTerm (← `(term| inner ℝ (2 : ℝ) (3 : ℝ)))
  let partialRendered ← renderTerm (← `(term| @Inner.inner ℝ ℝ customRealInner (2 : ℝ)))
  unless contains full "customRealInner" && count full "\\LeanCode{" == 1 &&
      contains partialRendered "customRealInner" && count partialRendered "\\LeanCode{" == 1 do
    throwError "local closed Real inner product lost or duplicated its dictionary: {full} / {partialRendered}"
end LocalRealInner

@[instance_reducible] private noncomputable def canonicalNormAlias : Norm ℝ := inferInstance
section AliasRealNorm
noncomputable local instance aliasRealNorm : Norm ℝ := canonicalNormAlias
run_cmd do
  let rendered ← renderTerm (← `(term| ‖(2 : ℝ)‖))
  unless contains rendered "\\lvert" && !contains rendered "\\operatorname{norm}" &&
      count rendered "\\LeanCode{" ≤ 1 do
    throwError "definitionally canonical alias changed concrete norm typography: {rendered}"
end AliasRealNorm

@[instance_reducible] private noncomputable def canonicalInnerAlias : Inner ℝ ℝ := inferInstance
section AliasRealInner
noncomputable local instance aliasRealInner : Inner ℝ ℝ := canonicalInnerAlias
run_cmd do
  let rendered ← renderTerm (← `(term| inner ℝ (2 : ℝ) (3 : ℝ)))
  unless contains rendered "\\cdot" && !contains rendered "\\operatorname{inner}" &&
      count rendered "\\LeanCode{" ≤ 1 do
    throwError "definitionally canonical alias changed concrete inner-product typography: {rendered}"
end AliasRealInner

namespace ScopedRealNorm
noncomputable scoped instance scopedRealNorm : Norm ℝ := normB
end ScopedRealNorm

open scoped ScopedRealNorm
run_cmd do
  let rendered ← renderTerm (← `(term| ‖(2 : ℝ)‖))
  unless contains rendered "scopedRealNorm" && count rendered "\\LeanCode{" == 1 do
    throwError "scoped Real norm lost or duplicated its dictionary: {rendered}"
