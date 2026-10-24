import Lean.ScopedEnvExtension
import Lean.Compiler.InitAttr
import Lean.Elab.Command

/-!
Typed presentation callbacks owned by Lean environments.

Only declaration names and priorities are serialized. Evaluated callbacks live
in the scoped extension state of an environment, never in a process-global
callback table. Importing another profile into another environment therefore
cannot change an already captured rendering environment.
-/

open Lean

namespace LeanPrint

/-- Portable registration evidence. Equal priorities use the most recently
activated registration, including Lean's deterministic module import order. -/
structure HookEntry where
  declaration : Name
  priority : Nat := 1000
  deriving Inhabited, Repr

/-- A callback is reconstructed from its checked declaration on import. -/
structure HookValue (α : Type) extends HookEntry where
  value : α

/-- A typed, persistent, scoped callback family. There is deliberately no
mutable `set` operation: registration is a Lean declaration attribute. -/
structure Hook (α : Type) where
  attributeName : Name
  valueTypeName : Name
  extension : ScopedEnvExtension HookEntry (HookValue α) (Array (HookValue α))
  deriving Nonempty

namespace Hook

structure Definition where
  name : Name
  valueTypeName : Name
  descr : String := "Register a scoped mathematical presentation callback"

/-- Initialize one typed callback family. As with Lean's own elaborator
attributes, the caller must ensure that `α` is the type named by
`valueTypeName`. Runtime evaluation checks every registered declaration against
that named type. There is no builtin callback table or mutable callback cache. -/
unsafe def init {α : Type} (definition : Definition)
    (extensionName : Name := by exact decl_name%) : IO (Hook α) := do
  let extension : ScopedEnvExtension HookEntry (HookValue α) (Array (HookValue α)) ←
    registerScopedEnvExtension {
      name := extensionName
      mkInitial := pure #[]
      ofOLeanEntry := fun _ entry => do
        let context ← read
        match context.env.evalConstCheck α context.opts definition.valueTypeName entry.declaration with
        | .ok value => return { toHookEntry := entry, value }
        | .error message => throw (IO.userError message)
      toOLeanEntry := (·.toHookEntry)
      addEntry := fun entries entry => entries.push entry
    }
  registerBuiltinAttribute {
    ref := extensionName
    name := definition.name
    descr := definition.descr
    applicationTime := .afterCompilation
    add := fun declaration stx kind => do
      let priority ← Attribute.Builtin.getPrio stx
      let value ← evalConstCheck α definition.valueTypeName declaration
      extension.add { declaration, priority, value } kind
  }
  return {
    attributeName := definition.name
    valueTypeName := definition.valueTypeName
    extension
  }

/-- Registrations in dispatch order: priority descending, then latest active
registration first. Sorting indices makes ties explicit rather than depending
on a sorting implementation's stability. -/
def entries (hook : Hook α) (environment : Environment) : Array (HookValue α) := Id.run do
  let entries := hook.extension.getState environment
  let ordered := (entries.mapIdx fun index entry => (index, entry)).qsort fun a b =>
    a.2.priority > b.2.priority || (a.2.priority == b.2.priority && a.1 > b.1)
  return ordered.map (·.2)

/-- All active callbacks. Composing partial rules is explicit at the typed
consumer, so a callback cannot accidentally retain another environment. -/
def getAll (hook : Hook α) : CoreM (Array α) := do
  return (hook.entries (← getEnv)).map (·.value)

/-- Compose partial recognition rules in dispatch order. `none` declines a
match; exceptions remain errors. Whole-policy overrides should use `get`.
Registrations are resolved once against this request's environment. -/
def firstSomeM [Monad m] [MonadLiftT CoreM m] (hook : Hook α)
    (apply : α → m (Option β)) : m (Option β) := do
  let callbacks ← hook.getAll
  for callback in callbacks do
    if let some result ← apply callback then return some result
  return none

/-- Resolve the highest-precedence callback against this request's environment. -/
def get (hook : Hook α) : CoreM (Option α) := do
  return (hook.entries (← getEnv))[0]?.map (·.value)

/-- Serializable snapshot of active registrations in activation order. -/
def snapshot (hook : Hook α) (environment : Environment) : Array HookEntry :=
  (hook.extension.getState environment).map (·.toHookEntry)

private unsafe def restoreUnsafe (hook : Hook α) (environment : Environment)
    (snapshot : Array HookEntry) : CoreM Environment := withEnv environment do
  let values ← snapshot.mapM fun entry => do
    let value ← evalConstCheck α hook.valueTypeName entry.declaration
    return { toHookEntry := entry, value : HookValue α }
  return hook.extension.modifyState environment fun _ => values

/-- Restore a portable snapshot in a descendant/importing environment. Callback
declarations are checked again; unavailable or incompatible declarations fail
explicitly. No closure or environment is serialized into the snapshot. -/
@[implemented_by restoreUnsafe]
opaque restore (hook : Hook α) (environment : Environment)
    (snapshot : Array HookEntry) : CoreM Environment

end Hook
end LeanPrint
