import Lean
import GridResults

/- Run after check.sh, in the directory containing the modules manifest.
   This audits declarations in the imported Lean environment. The reachability
   test uses types and bodies, including generated helpers and proof terms.
   It does not inspect machine code or infer asymptotic complexity. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ((← IO.FS.readFile "modules").splitOn "\n").filter (· != "")
  let mods : NameSet := .ofList (names.map Name.mkSimple)
  unless names.length == 68 && mods.size == names.length do
    throwError "Expected a manifest with 68 distinct project modules"
  let mut count := 0
  let mut thms := 0
  let mut found : NameSet := {}
  let mut axioms : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mods.contains mod do
      if (`OPAC).isPrefixOf name then throwError "Unlisted declaration {name} in {mod}"
      continue
    found := found.insert mod
    count := count + 1
    if let .thmInfo _ := info then thms := thms + 1
    if let .axiomInfo _ := info then throwError "Project axiom {name} in {mod}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{mod}.{name} depends on {ax}"
      axioms := axioms.insert ax
  for mod in mods do
    unless found.contains mod do throwError "Module {mod} missing or empty"
  IO.println s!"PASS {found.size} modules, {count} declarations, {thms} theorem constants (including generated declarations)"
  IO.println s!"Axioms used: {axioms.toList}"
  let roots := [``OPAC.Grid.forward, ``OPAC.Grid.backward, ``OPAC.Grid.jump, ``OPAC.Grid.transport]
  -- No Walk, Network, Bridge, or dissection module is permitted here.
  -- OPAC.Grid.walk in GridState only folds a prefix through advance.
  let allow : NameSet := .ofList [`GridCycle, `DP, `Margin, `Reflect, `Transport,
    `Diamond, `GridState, `Boundary, `Certificates, `Dyson, `Paths]
  let deny := [``OPAC.parts, ``OPAC.enumP, ``OPAC.Grid.mass, ``OPAC.Grid.cross, ``OPAC.Grid.cap,
    ``OPAC.execute, ``OPAC.prefixWalk, ``OPAC.follow]
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut touched : NameSet := {}
  let mut project : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Unknown dependency {n}"
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if mods.contains mod then
        unless allow.contains mod do throwError "Unexpected module {mod} for {n}"
        if deny.contains n then throwError "Excluded dependency {n}"
        touched := touched.insert mod
        project := project.insert n
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do pending := dep :: pending
  for mod in allow do
    unless touched.contains mod do throwError "Expected module {mod} missing in closure"
  IO.println s!"Roots: {roots}"
  IO.println s!"Reachable project modules ({touched.size}): {touched.toList}"
  IO.println s!"PASS {project.size} reachable project declarations. Excluded: {deny}"
  for n in project do IO.println s!"  {n}"
