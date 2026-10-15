import Math
import AnalysisDefsTargets.NavierStokes
import LeanPrint.Compiler
import experiments.performance.PacketEquivalence

/-! Isolated, real-declaration extraction profile. Run after dependencies are built:

  LEANPRINT_BENCH_OUTPUT=output/extraction-profile python3 scripts/build.py \
    experiments/performance/ExtractionProfile.lean

The timed phases reproduce `prettySelectedDocument` and `extractDocument` with
their captured environment and options. Import, vocabulary/context capture and
request capture are outside the samples. Set LEANPRINT_PROFILE_REPEATS to change
the default three samples, or LEANPRINT_PROFILE_CASE to 0, 1, or 2 to select one
case. Native cumulative timing buckets are available with `-Dprofiler=true
-Dprofiler.threshold=1000`; profiler overhead changes elapsed times, so run it
separately from the baseline samples. Set LEANPRINT_PROFILE_VALIDATE=0 only
after a validated run when collecting native cumulative profiler totals; this
omits two unmeasured equivalence replays from the profiler table. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option LeanPrint.compact true

open Lean Elab Term LeanPrint LeanPrint.Compiler LeanTeX

initialize registerTraceClass `LeanPrint.extraction

private def ms (start stop : Nat) : Json :=
  toJson ((stop - start).toFloat / 1000000.0)

private def stage (name : String) (start stop : Nat) : String × Json :=
  (name, ms start stop)

/-- Reconstruct the public extraction path with observation points. This is
experiment-only code; equivalence is checked against `extractDocument` below. -/
private def extractPhased (snapshot : Snapshot) : TermElabM (Core.Document × Json) :=
  withEnv snapshot.environment <| withOptions (fun _ => snapshot.options) do
    let mut printed : Array Json := #[]
    let mut restorationNs := 0
    let mut scopeNs := 0
    let mut printingNs := 0
    let mut metadataNs := 0
    let t0 ← IO.monoNanosNow
    let mut lastMetadata := t0
    for entry in snapshot.entries do
      let t ← IO.monoNanosNow
      let base ← restorePrinterSnapshot (← getEnv) entry.printerSnapshot
      let base ← restoreProfileSnapshot base entry.profileSnapshot
      let u ← IO.monoNanosNow
      restorationNs := restorationNs + (u - t)

      let exposed := snapshot.vocabulary.foldl (fun env name =>
        views.addEntry env (`exposed ++ name, {kind := "exposed", tex := ""}))
        (views.modifyState base fun _ => entry.viewsState)
      let env := presentationOverrides.modifyState exposed (fun _ => entry.overrides)
      let env := schemaFieldNames.modifyState env (fun _ => entry.fieldNames)
      let scopedEnv := notationRules.modifyState env (fun _ => entry.notations)
      let v ← IO.monoNanosNow
      scopeNs := scopeNs + (v - u)

      let j ← withEnv scopedEnv <| withOptions (·.setBool `LeanTeX.navigation true) <|
        withCurrHeartbeats <|
          ((declaration entry.name).run {familySubscripts := false, allowShadowing := false}).run' {}
      let w ← IO.monoNanosNow
      printingNs := printingNs + (w - v)

      let j := j.setObjVal! "title" (str entry.title)
        |>.setObjVal! "section" (str entry.sectionTitle)
        |>.setObjVal! "newPage" (toJson entry.newPage)
      let localSource := (authoredSpans.getState (← getEnv)).findSome? fun source =>
        if source.name == entry.name then some source else none
      let j := if let some source := localSource then
        j.setObjVal! "sourceSpan" (sourceSpanJson source)
          |>.setObjVal! "sourceOwner" (sourceOwnerJson source)
        else j
      let owner := declarationOwnerJson (← getEnv) entry.name
      printed := printed.push <| if localSource.isSome then j else
        match owner with
        | some owner => j.setObjVal! "sourceOwner" owner
        | none => j
      let x ← IO.monoNanosNow
      metadataNs := metadataNs + (x - w)
      lastMetadata := x
    let settings := views.getState (← getEnv)
    let glyphs := settings.toList.filterMap fun (n, v) =>
      if v.kind == "glyph" then some (n.getString!, str v.tex) else none
    let legacy := obj [
      ("schema", toJson (2 : Nat)), ("mode", str "pretty"),
      ("leanVersion", str Lean.versionString), ("title", str snapshot.title),
      ("preamble", str ("\\providecommand{\\LeanCode}[1]{\\texttt{#1}}\n" ++
        ((settings.find? `_preamble).map (·.tex) |>.getD ""))),
      ("glyphs", obj glyphs), ("declarations", toJson printed)]
    let t1 ← IO.monoNanosNow
    let document ← ofExcept <| Bridge.Legacy.document legacy
    let t2 ← IO.monoNanosNow
    let declarations := document.blocks.flatMap fun block => Id.run do
      let rec collect : Core.Block → Array Core.Declaration
        | .declaration declaration => #[declaration]
        | .section _ _ _ children | .inclusion _ children => children.flatMap collect
        | _ => #[]
      return collect block
    unless declarations.size == snapshot.requests.size do
      throwError "Declaration extraction changed the explicit selection inventory"
    let mut blocks := #[]
    let mut selections := #[]
    for declaration in declarations, request in snapshot.requests do
      unless declaration.id == request.name.toString do
        throwError "Declaration extraction changed requested name {request.name}"
      blocks := blocks.push <| .declaration
        { declaration with selectionKey := request.occurrenceId }
      selections := selections.push {
        key := request.occurrenceId,
        declarationId := some declaration.id : Core.Selection }
    let result := { document with blocks, selections := some selections }
    let t3 ← IO.monoNanosNow
    let observedNs := restorationNs + scopeNs + printingNs + metadataNs +
      (t1 - lastMetadata) + (t2 - t1) + (t3 - t2)
    return (result, Json.mkObj [
      ("snapshotRestorationMs", ms 0 restorationNs),
      ("scopeAssemblyMs", ms 0 scopeNs),
      ("declarationPrintingMs", ms 0 printingNs),
      ("metadataMs", ms 0 metadataNs),
      stage "legacyAssemblyMs" lastMetadata t1,
      stage "legacyConversionMs" t1 t2,
      stage "selectionConversionMs" t2 t3,
      ("unattributedBoundaryMs", ms 0 ((t3 - t0) - observedNs)),
      stage "extractionTotalMs" t0 t3])

run_elab do
  let output := System.FilePath.mk <|
    (← IO.getEnv "LEANPRINT_BENCH_OUTPUT").getD "output/extraction-profile"
  IO.FS.createDirAll output
  let repeats := ((← IO.getEnv "LEANPRINT_PROFILE_REPEATS").bind String.toNat?).getD 3
  let selectedCase := (← IO.getEnv "LEANPRINT_PROFILE_CASE").bind String.toNat?
  let validate := !(["0", "false"].contains ((← IO.getEnv "LEANPRINT_PROFILE_VALIDATE").getD "1"))
  let vocabulary := (entries.getState (← getEnv)).map (·.name)
  let context ← capturePresentationContext vocabulary
  let names := #[``NavierStokes.FiniteResidual.Decomposition,
    ``NavierStokes.FiniteCorrection.IsState,
    ``NavierStokes.SignedMeanGain.NativeData]
  let mut cases : Array Json := #[]
  for i in [:names.size] do
    if selectedCase.isSome && selectedCase != some i then continue
    let name := names[i]!
    let snapshot ← capture #[{name, occurrenceId := s!"benchmark/{i}"}]
      "Large selected declaration" (some context)
    let mut samples : Array Json := #[]
    let mut finalPacketBytes := 0
    for _ in [:repeats] do
      let (document, phases) ← withTraceNode `LeanPrint.extraction
        (fun _ => return m!"{name}") (extractPhased snapshot) (tag := name.toString)
      let t0 ← IO.monoNanosNow
      let compiled ← ofExcept <| compileDocument document
      let t1 ← IO.monoNanosNow
      let packet := compiled.toJson.compress
      finalPacketBytes := packet.utf8ByteSize
      samples := samples.push <| phases.setObjVal! "planningAndValidationMs" (ms t0 t1)
        |>.setObjVal! "packetBytes" (toJson finalPacketBytes)
    if validate then
      -- Check the experimental path against the public API's actual planned
      -- packet once per declaration, outside the samples.
      let saved ← saveState
      let publicDocument ← extractDocument snapshot
      let publicCompiled ← ofExcept <| compileDocument publicDocument
      saved.restore
      let (checkDocument, _) ← extractPhased snapshot
      let checkedCompiled ← ofExcept <| compileDocument checkDocument
      if let .error difference := LeanPrint.Performance.comparePackets publicCompiled.toJson checkedCompiled.toJson then
        IO.FS.writeFile (output / s!"equivalence-public-{i}.json") publicCompiled.toJson.pretty
        IO.FS.writeFile (output / s!"equivalence-phased-{i}.json") checkedCompiled.toJson.pretty
        throwError "Profiled extraction diverges from public extraction for {name}: {difference}"
    cases := cases.push <| Json.mkObj [
      ("name", toJson name.toString), ("packetBytes", toJson finalPacketBytes),
      ("samples", toJson samples)]
    IO.println s!"Profiled {name}: {finalPacketBytes} bytes, {repeats} samples"
  IO.FS.writeFile (output / "extraction-profile.json") <| (Json.mkObj [
    ("toolchain", toJson Lean.versionString),
    ("vocabularyEntries", toJson vocabulary.size),
    ("repeats", toJson repeats), ("validatedAgainstPublic", toJson validate),
    ("cases", toJson cases)]).pretty ++ "\n"
