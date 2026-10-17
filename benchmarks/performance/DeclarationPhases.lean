import Math
import AnalysisDefsTargets.NavierStokes
import LeanPrint.Compiler

/-! Selected-declaration timing, using the real imported Navier owner and
public compiler stages. Import/build/session setup and context/request capture
are outside these timings.
The three names are the largest declaration blocks in the recorded corpus.
No source or profile is synthesized by this benchmark. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option LeanPrint.compact true

open Lean Elab Term LeanPrint LeanPrint.Compiler

private def ms (start stop : Nat) : Json := toJson ((stop - start).toFloat / 1000000.0)

run_elab do
  let output := System.FilePath.mk <| (← IO.getEnv "LEANPRINT_BENCH_OUTPUT").getD "output/host-performance"
  IO.FS.createDirAll output
  let vocabulary := (entries.getState (← getEnv)).map (·.name)
  let context ← capturePresentationContext vocabulary
  let names := #[``NavierStokes.FiniteResidual.Decomposition,
    ``NavierStokes.FiniteCorrection.IsState, ``NavierStokes.SignedMeanGain.NativeData]
  let mut cases : Array Json := #[]
  for i in [:names.size] do
    let name := names[i]!
    let snapshot ← capture #[{name, occurrenceId := s!"benchmark/{i}"}]
      "Large selected declaration" (some context)
    let mut samples : Array Json := #[]
    let mut bytes := 0
    for _ in [:3] do
      let t0 ← IO.monoNanosNow
      let document ← extractDocument snapshot
      let t1 ← IO.monoNanosNow
      let compiled ← ofExcept <| compileDocument document
      let t2 ← IO.monoNanosNow
      let wire := compiled.toJson
      let t3 ← IO.monoNanosNow
      let text := wire.compress
      bytes := text.utf8ByteSize
      let t4 ← IO.monoNanosNow
      samples := samples.push <| Json.mkObj [
        ("packetBytes", toJson bytes),
        ("extractionMs", ms t0 t1), ("planningAndValidationMs", ms t1 t2),
        ("jsonTreeMs", ms t2 t3), ("jsonTextMs", ms t3 t4),
        ("compilerTotalMs", ms t0 t4)]
      IO.FS.writeFile (output / s!"declaration-{i}.json") text
    cases := cases.push <| Json.mkObj [
      ("name", toJson name.toString), ("packet", toJson s!"declaration-{i}.json"),
      ("bytes", toJson bytes), ("samples", toJson samples)]
    IO.println s!"Measured {name}: {bytes} bytes, three compiler samples"
  IO.FS.writeFile (output / "lean.json") <| (Json.mkObj [
    ("toolchain", toJson Lean.versionString), ("vocabularyEntries", toJson vocabulary.size),
    ("cases", toJson cases)]).pretty ++ "\n"
