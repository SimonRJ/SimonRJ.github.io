import Lean
open Lean Elab

/-- Print, for every tactic in the given file, its source range and the
goals before and after it, as JSON lines. -/
partial def walk (fm : FileMap) (ctx? : Option ContextInfo) (t : InfoTree) : IO (List Json) := do
  match t with
  | .context pc t' => walk fm (pc.mergeIntoOuter? ctx?) t'
  | .hole _ => return []
  | .node i cs =>
    let mut out : List Json := []
    if let some ctx := ctx? then
      if let .ofTacticInfo ti := i then
        if let (some p, some q) := (ti.stx.getPos?, ti.stx.getTailPos?) then
          let pp (mctx : MetavarContext) (gs : List MVarId) : IO (List String) :=
            gs.mapM fun g => do
              let f ← ({ ctx with mctx := mctx }).runMetaM {} (Meta.ppGoal g)
              return f.pretty
          let before ← pp ti.mctxBefore ti.goalsBefore
          let after ← pp ti.mctxAfter ti.goalsAfter
          let a := fm.toPosition p
          let b := fm.toPosition q
          out := out ++ [Json.mkObj [("kind", toJson ti.stx.getKind.toString),
            ("l0", toJson a.line), ("c0", toJson a.column),
            ("l1", toJson b.line), ("c1", toJson b.column),
            ("before", toJson before), ("after", toJson after)]]
    for c in cs do
      out := out ++ (← walk fm ctx? c)
    return out

def main (args : List String) : IO Unit := do
  let file := args[0]!
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let cmdState := { Command.mkState env messages {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  for m in s.commandState.messages.toList do
    if m.severity == .error then IO.eprintln (← m.toString)
  for t in s.commandState.infoState.trees.toList do
    for j in (← walk inputCtx.fileMap none t) do
      IO.println j.compress
