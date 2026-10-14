import VersoManual
open Verso.Genre Manual InlineLean

#doc (Manual) "LiveVerso — a mathematical notebook" =>

# Instant prose

Verso uses *bold*, _emphasis_, and $`\forall n \in \mathbb{N},\; n + 0 = n`.
This paragraph remains responsive even when a later Lean example is expensive.

* The parser and base HTML renderer come directly from Verso.
* Select *Render correctly* for fully elaborated examples and references.

# A checked example

```lean
example (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
```

# Notes

An editable footnote[^speed] and a [Verso reference][verso].

[^speed]: The fast process does not elaborate proofs.

[verso]: https://verso.lean-lang.org/
