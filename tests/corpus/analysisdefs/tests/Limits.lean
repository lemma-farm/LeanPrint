import Math
import LeanPrint.Export
open Lean Meta Elab Command Term
elab "#renders " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

elab "#renders " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  if (rendered.splitOn needle.getString).length > 1 then
    throwError "Did not expect {needle.getString} in {rendered}"


open Filter Topology
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝 a) (𝓝 b)) contains "\\lim_{t\\to a}"
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝[>] a) (𝓝 b)) contains "\\to a^{+}"
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝[<] a) (𝓝 b)) contains "\\to a^{-}"
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝[≠] a) (𝓝 b)) contains "\\ne a"
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝[≥] a) (𝓝 b)) contains "\\in "
#renders (fun (f : ℕ → ℝ) (b : ℝ) => Tendsto f atTop (𝓝 b)) contains "\\to +\\infty"
#renders (fun (f : ℝ → ℝ) => Tendsto f atBot atTop) contains "\\xrightarrow"
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝 a) (𝓝[>] b)) contains "b^{+}"
#renders (fun (f : ℝ → ℝ) (a : ℝ) => limsup f (𝓝[<] a)) contains "\\limsup_{r\\to a^{-}}"
#renders (fun (f : ℕ → ℝ) => liminf f atTop) contains "\\liminf_{r\\to +\\infty}"
#renders (fun (f : ℝ → ℝ) (s : Set ℝ) (a : ℝ) => limsup f (𝓝[s] a)) contains "r\\in s"
#renders (fun (f : ℕ → ℝ) (l : Filter ℕ) (b : ℝ) => Tendsto f l (𝓝 b)) contains "t\\to l"
#renders (fun (f : ℝ → ENNReal) => Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ⊤)) contains "^{+}"
#renders (fun (f g : ℝ → ℝ) (a b : ℝ) =>
  Tendsto (fun x => f x + g x) (𝓝 a) (𝓝 b)) contains "\\bigl["
#renders (fun (f : ℝ → ℝ) (a b : ℝ) => Tendsto f (𝓝 a) (𝓝[<] b)) contains "b^{-}"
#renders (fun (f : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) =>
  Tendsto f (𝓝 a) (𝓝[s] b)) contains "\\in s"
#renders (fun (f : ℝ → ℝ) => Tendsto f atTop atBot) contains "-\\infty"

#renders (fun (f : ℝ → ℝ) (a b c : ℝ) =>
  Tendsto f (𝓝[>] (a + b)) (𝓝 c)) contains "(a + b)^{+}"
