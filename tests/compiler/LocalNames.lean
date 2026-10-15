import LeanPrint.Mathematics

open Lean Meta Elab Term LeanTeX LeanPrint MathPresentation

private def expectName (x : Expr) (expected : String) : LatexPrinterM Unit := do
  let actual := (← variableName x.fvarId!).plain
  unless actual == expected do
    throwError "Expected binder name {expected}, got {actual}"

private def aliasEnv (env : Environment) (x : Expr) (name : String) : Environment :=
  views.addEntry env (`localName ++ x.fvarId!.name, { kind := "symbol", tex := name })

private def checkNames : LatexPrinterM Unit := do
  unless (← get).localNameIndex.isNone do
    throwError "A new printer run inherited a name index"
  withLocalDeclD `x (mkConst ``Nat) fun first =>
    withLocalDeclD `x (mkConst ``Nat) fun second => do
      expectName first "x"
      expectName second "(x)_{1}"
      expectName first "x"
      let environment ← getEnv
      -- Same FVar identities, different aliases, and restoration of the outer
      -- presentation must each choose their own collision ordinals.
      withEnv (aliasEnv environment first "y") do
        expectName second "x"
        expectName first "y"
      expectName second "(x)_{1}"
      withEnv (aliasEnv (aliasEnv environment first "α") second "α") do
        expectName second "(α)_{1}"
      expectName second "(x)_{1}"
      -- A scoped override wins over the static view of the first binder.
      let override := presentationOverrides.modifyState environment fun state =>
        state.insert (`localName ++ first.fvarId!.name) { kind := "symbol", tex := "z" }
      withEnv override do expectName second "x"
      expectName second "(x)_{1}"
      -- Captured attribute snapshots are also part of the environment key.
      let captured := capturedAttributes.modifyState environment fun _ => some {
        names := ({} : NameMap View).insert (`localName ++ first.fvarId!.name)
          { kind := "symbol", tex := "z" } }
      withEnv captured do expectName second "x"
      expectName second "(x)_{1}"
      -- Structured local presentations take precedence without being cached.
      let structured := localPresentation.modifyState environment fun state =>
        state.insert (`localName ++ first.fvarId!.name)
          (.reference { identity := .local first.fvarId!, occurrence := 99 } (.text "z"))
      withEnv structured do expectName second "x"
      expectName second "(x)_{1}"
      -- Contexts can change an existing binder's userName without changing IDs.
      let context ← getLCtx
      withLCtx (context.setUserName first.fvarId! `y) (← getLocalInstances) do
        expectName second "x"
      expectName second "(x)_{1}"
      withLocalDeclD `x (mkConst ``Nat) fun third => do
        expectName third "(x)_{2}"
        expectName second "(x)_{1}"
      expectName second "(x)_{1}"
      -- Only collision ordinals are reused: each ordinary printer invocation
      -- must still allocate a distinct semantic reference occurrence.
      withOptions (·.setBool `LeanTeX.navigation true) do
        let before := (← get).nextOccurrence
        let a ← latexPP second
        let b ← latexPP second
        let .reference ra _ := a.render.1 | throwError "Missing first binder reference"
        let .reference rb _ := b.render.1 | throwError "Missing second binder reference"
        unless ra.identity == .local second.fvarId! && rb.identity == ra.identity &&
            ra.occurrence == before && rb.occurrence == before + 1 do
          throwError "Name indexing reused or changed semantic occurrences"
  -- Preview mode changes an earlier binder's spelling and hence another
  -- binder's collision ordinal, even with the same context and environment.
  withLocalDeclD `_x (mkConst ``Nat) fun _ =>
    withLocalDeclD `other (mkConst ``Nat) fun second => do
      let styled := "\\textcolor{#666666}{x}"
      withEnv (aliasEnv (← getEnv) second styled) do
        withOptions (·.setBool `LeanPrint.previewStyle false) do
          expectName second styled
        withOptions (·.setBool `LeanPrint.previewStyle true) do
          expectName second ("(" ++ styled ++ ")_{1}")
        withOptions (·.setBool `LeanPrint.previewStyle false) do
          expectName second styled

run_elab do
  (checkNames.run {}).run' {}
  -- A second request starts from an empty index even in the same host task.
  (checkNames.run {}).run' {}
