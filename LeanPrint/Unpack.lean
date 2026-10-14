import Lean

/-! Checked, field-local constructor patterns for ordinary structures. -/
open Lean Meta Elab Command Term Parser
namespace LeanPrint

syntax (name := unpackField) "unpack% " ident " as " term " in " term : term

@[term_elab unpackField]
def elabUnpackField : TermElab := fun stx expected => do
  let some source ← resolveId? stx[1] (withInfo := true) | throwErrorAt stx[1] "unknown unpack parameter"
  unless source.isFVar do throwErrorAt stx[1] "unpack expects a local parameter"
  let sourceType ← whnf (← inferType source)
  unless (getStructureInfo? (← getEnv) (sourceType.getAppFn.constName?.getD .anonymous)).isSome do
    throwErrorAt stx[1] "unpack expects a product or structure parameter"
  let sourceSyntax ← exprToSyntax source
  let hidden ← mkFreshUserName `unpacked
  let lctx := (← getLCtx).setUserName source.fvarId! hidden
  withLCtx lctx (← getLocalInstances) <|
    withAutoBoundImplicitForbiddenPred (· == stx[1].getId) do
    let result ← elabTerm (← `(match (generalizing := false) ($sourceSyntax) with
      | $(⟨stx[3]⟩):term => $(⟨stx[5]⟩):term)) expected
    return mkMData (KVMap.empty.setBool `LeanPrint.unpack true) result

/-- Term form of the same checked unpack used in structure fields. -/
macro "unpack " source:ident " as " pattern:term " in " body:term : term =>
  `(unpack% $source as $pattern in $body)

def unpackClause := leading_parser
  " unpack " >> ident >> " as " >> termParser

def unpackStructure := leading_parser
  (Parser.Command.structureTk <|> Parser.Command.classTk) >>
  Parser.Command.declId >>
  ppIndent (Parser.Command.optDeclSig >> optional Parser.Command.«extends») >>
  many1 unpackClause >>
  " where " >> optional Parser.Command.structCtor >> Parser.Command.structFields >>
  Parser.Command.optDeriving

@[command_parser] def unpackDeclaration := leading_parser
  Parser.Command.declModifiers false >> unpackStructure

private def wrapField (clauses : Array Syntax) (body : Syntax) : MacroM Syntax := do
  let mut body := body
  for clause in clauses.reverse do
    body ← `(unpack% $(⟨clause[1]⟩):ident as $(⟨clause[3]⟩):term in $(⟨body⟩):term)
  return body

private partial def wrapFieldTypes (clauses : Array Syntax) (stx : Syntax)
    (binders : Syntax := mkNullNode) : MacroM Syntax := do
  if stx.isOfKind ``Parser.Command.optDeclSig || stx.isOfKind ``Parser.Command.declSig then
    let optional := stx.isOfKind ``Parser.Command.optDeclSig
    let typeSpec := if optional then stx[1][0] else stx[1]
    if typeSpec.isMissing then
      Macro.throwErrorAt stx "unpack fields require an explicit type"
    let mut type := typeSpec[1]
    unless stx[0].getArgs.isEmpty do
      type := Syntax.node stx.getHeadInfo ``Parser.Term.forall
        #[mkAtom "∀", stx[0], mkNullNode, mkAtom ",", type]
    let typeSpec := typeSpec.setArg 1 (← wrapField clauses type)
    return (stx.setArg 0 mkNullNode).setArg 1
      (if optional then mkNullNode #[typeSpec] else typeSpec)
  if stx.isOfKind ``Parser.Term.binderTactic then
    Macro.throwErrorAt stx "unpack requires a checked default: write := (by ...) instead of an auto-parameter tactic"
  if stx.isOfKind ``Parser.Term.binderDefault then
    let mut value := stx[1]
    unless binders.getArgs.isEmpty do
      let bs : TSyntaxArray ``Parser.Term.funBinder := binders.getArgs.map (⟨·⟩)
      value ← `(fun $bs* => $(⟨value⟩):term)
    return stx.setArg 1 (← wrapField clauses value)
  let binders := match stx.getArgs.find? (fun a =>
      a.isOfKind ``Parser.Command.optDeclSig || a.isOfKind ``Parser.Command.declSig) with
    | some sig => sig[0]
    | none => binders
  let args ← stx.getArgs.mapM (fun arg => wrapFieldTypes clauses arg binders)
  return stx.modifyArgs (fun _ => args)

@[macro unpackDeclaration]
def expandUnpack : Macro := fun stx => do
  let d := stx[1]
  if d[7][0].getArgs.isEmpty then
    Macro.throwErrorAt d "unpack requires at least one explicitly typed field"
  let fields ← wrapFieldTypes d[4].getArgs d[7]
  let body := mkNullNode #[d[5], d[6], fields]
  let ordinary := Syntax.node d.getHeadInfo ``Parser.Command.structure
    #[d[0], d[1], d[2], d[3], body, d[8]]
  return Syntax.node stx.getHeadInfo ``Parser.Command.declaration #[stx[0], ordinary]

end LeanPrint
