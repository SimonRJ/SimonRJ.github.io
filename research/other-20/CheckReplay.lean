import Lean
open Lean

/-! Recheck the project constants against the upstream environment.
    Modules must be given in import order, one name per line. -/

/-! The next section follows `Lean/Replay.lean` of Lean 4.19.0 (Kim Morrison,
    Apache 2.0). It adds each declaration to the environment of the kernel
    itself, because the environment of the elaborator does not accept private
    auxiliary names that agree in two modules. -/

namespace KernelReplay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match Kernel.Environment.addDeclCore (← get).env 0 d none with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"


def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) :
    IO Kernel.Environment := do
  let mut remaining : NameSet := {}
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end KernelReplay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file := args.headD "modules.txt"
  let names := ((← IO.FS.readFile file).splitOn "\n").map String.trim |>.filter (· != "")
  if names.isEmpty then throw (IO.userError "No project modules")
  let mut upstream : NameSet := {}
  let mut seen : NameSet := {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut skipped := 0
  for name in names do
    let n := name.toName
    let (data, _) ← readModuleData (← findOLean n)
    for dep in data.imports do
      unless dep.runtimeOnly || seen.contains dep.module do
        unless [`Init, `Std, `Mathlib, `Lean].any (fun p => p.isPrefixOf dep.module) do
          throw (IO.userError s!"Unlisted prerequisite {dep.module} of {n}")
        upstream := upstream.insert dep.module
    seen := seen.insert n
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        skipped := skipped + 1
        continue
      if info.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {info.name}")
      match info with
      | .axiomInfo _ => throw (IO.userError s!"Project axiom {info.name}")
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      cs := cs.insert info.name info
  IO.println s!"Project modules {names.length}, safe constants {cs.size}, theorem entries {thms}, skipped partial or unsafe declarations {skipped}"
  let deps : Array Import := upstream.toList.toArray.map (fun n => {module := n})
  let env ← importModules deps {}
  for (key, _) in cs do
    if env.contains key then throw (IO.userError s!"Already in base {key}")
  for key in [`SignLaws.alternating_negative, `SignLaws.alternating_vanishing, `SignLaws.edge, `SignLaws.alternating_edge, `SignLaws.Hook.some_zeros, `SignLaws.Interior.inside, `SignLaws.wreath_zeros, `SignLaws.even_signed_zeros, `SignLaws.every_wreath_share, `SignLaws.every_even_signed_share, `SignLaws.every_row_share, `SignLaws.every_alternating_share] do
    let some ci := cs[key]? | throw (IO.userError s!"No declaration {key}")
    for ref in ci.type.getUsedConstants do
      unless env.contains ref do throw (IO.userError s!"Project symbol {ref} in type of {key}")
    IO.println s!"Statement of {key} uses only upstream symbols."
  for key in [`SignLaws.Master.master_formula, `SignLaws.Master.admissible_share, `SignLaws.odd_column, `SignLaws.shape_cumulants, `SignLaws.Shape.generating, `SignLaws.short_columns, `SignLaws.odd_short_columns, `SignLaws.two_even_columns, `SignLaws.Fix.joint_exists, `SignLaws.odd_long_column, `SignLaws.even_long_column, `SignLaws.column_segment, `SignLaws.column_zero_segment, `SignLaws.alternating_negative, `SignLaws.alternating_vanishing, `SignLaws.edge, `SignLaws.alternating_edge, `SignLaws.Hook.some_zeros, `SignLaws.Interior.inside, `SignLaws.wreath_zeros, `SignLaws.even_signed_zeros, `SignLaws.every_wreath_share, `SignLaws.every_even_signed_share, `SignLaws.every_row_share, `SignLaws.every_alternating_share] do
    unless cs.contains key do throw (IO.userError s!"No declaration {key}")
    IO.println s!"Final theorem {key} is part of the replay."
  IO.println "Replaying all safe declarations through the Lean kernel."
  let out ← KernelReplay.replay cs env.toKernelEnv
  for (key, _) in cs do
    unless (out.find? key).isSome do throw (IO.userError s!"Missing {key}")
  IO.println "PASS. All listed safe declarations replayed. No project axiom or sorryAx."
