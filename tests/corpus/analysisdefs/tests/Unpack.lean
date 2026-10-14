import LeanPrint.Export

structure Bounds (data : Nat × Nat) : Prop
  unpack data as ⟨a, b⟩
where
  ordered : a ≤ b
  reflexive : a + b = a + b

example (data : Nat × Nat) (h : Bounds data) : data.1 ≤ data.2 := h.ordered
example (data : Nat × Nat) (h : data.1 ≤ data.2) : Bounds data := ⟨h, rfl⟩

/-- error: Unknown identifier `data` -/
#guard_msgs in
structure Bad (data : Nat × Nat) : Prop
  unpack data as ⟨a, b⟩
where
  bad : data.1 = a

structure Payload where
  n : Nat
  i : Fin n

structure Dependent (data : Payload) : Prop
  unpack data as ⟨n, i⟩
where
  bounded : i.val < n

example (data : Payload) (h : Dependent data) : data.i.val < data.n := h.bounded

structure Nested (data : (Nat × Nat) × Nat) : Prop
  unpack data as ⟨⟨a, b⟩, c⟩
where
  bound : a + b ≤ c
  shadow : ∀ data : Nat, data = data

structure Multiple (p q : Nat × Nat) : Prop
  unpack p as ⟨a, b⟩
  unpack q as ⟨c, d⟩
where
  bound : a + b ≤ c + d

structure Defaults (data : Nat × Nat)
  unpack data as ⟨a, b⟩
where
  value : Nat := a + b

example (data : Nat × Nat) : ({} : Defaults data).value = data.1 + data.2 := rfl

structure Parameterized (data : Payload)
  unpack data as ⟨n, i⟩
where
  action (j : Fin n) : Nat := i.val + j.val

example (data : Payload) (j : Fin data.n) :
    ({} : Parameterized data).action j = data.i.val + j.val := rfl

structure Inherited (data : Nat × Nat) extends Bounds data
  unpack data as ⟨a, b⟩
where
  extra : a + b = b + a

structure CheckedDefault (data : Nat × Nat)
  unpack data as ⟨a, b⟩
where
  value : Nat := (by exact a + b)

/-- error: Unknown identifier `data` -/
#guard_msgs in
structure HiddenInDefault (data : Nat × Nat)
  unpack data as ⟨a, b⟩
where
  value : Nat := (by exact data.1)

/-- error: unpack requires a checked default: write := (by ...) instead of an auto-parameter tactic -/
#guard_msgs in
structure DeferredDefault (data : Nat × Nat)
  unpack data as ⟨a, b⟩
where
  value : Nat := by exact data.1

open Lean Elab Command in
run_elab do
  let entries := LeanPrint.sourceEntries.getState (← getEnv)
  let some entry := entries.find? (·.name == `Bounds) | throwError "Missing structure source"
  unless (entry.source.splitOn "unpack data as").length == 2 do
    throwError "Reference view must retain the original unpack clause"

-- The public term form uses the same checked scope, including nested records.
def unpackPair (p : Nat × Nat) : Nat :=
  unpack p as ⟨a, b⟩ in a + b
example (p : Nat × Nat) : unpackPair p = p.1 + p.2 := rfl

def unpackNested (p : (Nat × Nat) × Nat) : Nat :=
  unpack p as ⟨⟨a, b⟩, c⟩ in a + b + c
example (p : (Nat × Nat) × Nat) : unpackNested p = p.1.1 + p.1.2 + p.2 := rfl

/-- error: Unknown identifier `p` -/
#guard_msgs in
 def invalidUnpackTerm (p : Nat × Nat) : Nat :=
  unpack p as ⟨a, _⟩ in p.1 + a
