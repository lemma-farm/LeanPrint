import LeanPrint.BasicStructures

open Lean Elab Command Term Meta

elab "#basic " t:term " contains " "[" pieces:str,* "]" : command => do
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let rendered ← LeanTeX.run_latexPP e {}
    let expected := pieces.getElems.map TSyntax.getString
    if (rendered.splitOn "PrintUnsupported").length > 1 then
      throwError "Unsupported expression: {rendered}"
    for fragment in expected do
      unless (rendered.splitOn fragment).length > 1 do
        throwError "Expected {fragment} in {rendered}"

open scoped BigOperators
@[tex_name "n"] def n : ℕ := 3
@[tex_name "k"] def k : ℕ := 2
@[tex_name "x"] def x : ℝ := 1
@[tex_name "y"] def y : ℝ := 2
@[tex_name "z"] def z : ℂ := 1
@[tex_name "xs"] def xs : List ℝ := [1, 2]
@[tex_name "f"] def f : ℝ → ℝ := id
@[tex_name "F"] def F : Filter ℝ := Filter.atTop
@[tex_name "S"] def S : Set ℝ := Set.univ
@[tex_name "P"] def P : ℝ → Prop := fun x => 0 < x

#basic (min x y) contains ["min", "x", "y"]
#basic (max x y) contains ["max", "x", "y"]
#basic (starRingEnd ℂ z) contains ["conj", "z"]
#basic (Function.update f x y x) contains ["mapsto", "x", "y"]
#basic (f^[n]) contains ["circ", "n", "f"]
#basic (Filter.comap f F) contains ["comap", "f", "F"]
#basic (Filter.principal S) contains ["mathcal P", "S"]
#basic (Filter.Eventually P F) contains ["forall", "F", "P"]
#basic (Finset.range n) contains ["mathbb N", "<n"]
#basic (∏ i ∈ Finset.range n, (i : ℝ)) contains ["prod", "n"]
#basic (List ℝ) contains ["List", "mathbb R"]
#basic xs.length contains ["length", "xs"]
#basic (List.map f xs) contains ["map", "f", "xs"]
#basic (List.replicate n x) contains ["replicate", "n", "x"]
#basic xs.prod contains ["prod", "xs"]
#basic (CommRing ℝ) contains ["CommRing", "mathbb R"]
#basic (Field ℝ) contains ["Field", "mathbb R"]
#basic (Prod.fst : ℝ × ℝ → ℝ) contains ["pi_1"]
#basic (Prod.snd : ℝ × ℝ → ℝ) contains ["pi_2"]
#basic (Complex.exp z) contains ["exp", "z"]
#basic (Complex.log z) contains ["log", "z"]
#basic ({x} : Set ℝ) contains ["x"]
#basic (sSup S) contains ["sup", "S"]
#basic n.factorial contains ["n", "!"]
#basic (n.choose k) contains ["binom", "n", "k"]
#basic (Nat.ceil x) contains ["lceil", "x", "rceil_+"]
#basic (Metric.closedBall x y) contains ["overline B", "x", "y"]
#basic (WithTop ℝ) contains ["sqcup", "top", "mathbb R"]
#basic (AddSubgroup.zmultiples z) contains ["mathbb Z", "z"]

@[tex_name "g"] def g : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
@[tex_name "h"] def h : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
@[tex_name "U"] def U : ℕ → Set ℝ := fun _ => Set.univ
#basic (g.comp h) contains ["g", "circ", "h"]
#basic (LocallyFinite U) contains ["U", "locally finite"]

section
attribute [local tex_name "CustomExp"] Complex.exp
attribute [local tex_name "CustomMin"] Min.min
attribute [local tex_name "CustomSingleton"] Singleton.singleton
#basic (Complex.exp z) contains ["CustomExp", "z"]
#basic (min x y) contains ["CustomMin", "x", "y"]
#basic ({x} : Set ℝ) contains ["CustomSingleton", "x"]
end

#basic (Norm.norm : ℝ → ℝ) contains ["lVert", "rVert"]
#basic (Compl.compl : Set ℝ → Set ℝ) contains ["compl"]
#basic (insert x S) contains ["insert", "x", "S"]


#basic (fun n : ℤ => n.natAbs) contains [r"\lvert n\rvert", r"\mathbb N"]
#basic (Int.natAbs (-3)) contains [r"\lvert", "- 3", r"\rvert_{\mathbb N}"]
#basic (fun n : ℤ => n.natAbs - 1) contains [r"\mathbb N", " - 1"]


#basic Complex.ofReal contains [r"\iota", r"\mathbb R", r"\mathbb C"]
#basic (Complex.ofReal '' S) contains [r"\iota", "[S]"]
#basic (BddAbove S) contains ["S", "bounded above"]
#basic (BddBelow S) contains ["S", "bounded below"]
#basic (HEq (1 : ℕ) (1 : ℤ)) contains ["heterogeneously equal", r"\mathbb{N}", r"\mathbb{Z}"]
#basic (fun p q : Prop => HEq p q) contains ["heterogeneously equal", r"\text{a proposition}"]


#basic ([] : List ℝ) contains ["[]"]
#basic ([1, 2, 1] : List ℝ) contains ["[1,2,1]"]
#basic (fun xs : List ℝ => 1 :: xs) contains ["::", "xs"]
#basic (∃! x : ℝ, x = 0) contains [r"\exists!", "x = 0"]
#basic (fun i : ℕ => Finset.antidiagonal i) contains [r"\mid", "=i"]
#basic ({0, 2, 3} : Finset (Fin 5)) contains [r"\{0,2,3\}"]
#basic (fun (a b : ℝ) (hab : a < b) (g : ℝ → ℂ) (m : ℤ) => fourierCoeffOn hab g m)
  contains [r"\frac{1}{b - a}", r"\int_{a}^{b}", r"-2\pi\mathrm{i}", "g(x)", "dx"]

#basic (IsClosed S) contains ["S", "is closed"]
#basic (Set.indicator S f x) contains [r"\begin{cases}", "f(x)", r"x\in S", "otherwise"]
#basic (Set.indicator S (fun x : ℝ => (x, x + 1)) x) contains ["otherwise", "x + 1"]

#basic (fun (β : List ℝ) (i : Fin β.length) => β.get i) contains [r"\beta_{i}"]
#basic (Int.floor (-3 / 2 : ℝ)) contains [r"\lfloor", r"\rfloor"]
#basic Complex.ofRealCLM contains [r"\iota", r"\mathbb R", r"\mathbb C"]
#basic (fun (J : ℕ) (g : ℕ → ℝ) => ∑ j ∈ Finset.Icc 1 J, g j)
  contains [r"\sum_{1\leq j\leq J}"]

#basic (NontriviallyNormedField ℝ) contains ["nontrivially normed field"]
#basic (NormedRing ℝ) contains ["normed ring"]
#basic (fun i j : Fin 4 => Pi.single i (1 : ℝ) j)
  contains [r"\begin{cases}1", "j=i", "otherwise"]
#basic (fun k : Fin 3 => Fin.castSucc (Fin.castSucc k)) contains ["k"]
#basic (fun xs ys : List ℝ => xs ++ ys) contains ["xs", "smallfrown", "ys"]
#basic (id : ℝ → ℝ) contains ["id", r"\mathbb R"]

#basic (ℝ →ᵇ ℝ) contains ["C_b", r"\mathbb R"]
