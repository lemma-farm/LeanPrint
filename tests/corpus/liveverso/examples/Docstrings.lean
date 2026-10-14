import Mathlib.Data.Nat.Basic

set_option doc.verso true

/-!
# A live mathematical notebook

Edit this sentence. The preview updates from the unsaved buffer, even while Lean is busy.

For every natural number $`n`, we have $$`n + 0 = n`.

* _Faithful markup_: Verso interprets a single {lit}`*` as bold.
* *Checked names*: {name}`Nat.add_zero` is resolved during a full render.

> A prose edit should never wait for an unrelated proof.
-/

/-- Adding zero preserves a natural number. See {name}`Nat.add_zero`.

The identity is $`n + 0 = n`.
-/
theorem liveVerso_add_zero (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
