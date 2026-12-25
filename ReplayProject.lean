module

/-
A second way to replay the project with Lean's own kernel. Start from the
external imports alone and replay all local declarations together. This
file is a verification tool and is never imported by the proof.
-/
public import Lean.CoreM
public import Lean.Replay

open Lean

def belongs (m : Name) : Bool :=
  (`PlanarWords).isPrefixOf m || (`PaperLib).isPrefixOf m

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  unless names.contains `PlanarWords do
    throw <| IO.userError "Expected the project import root among the arguments"
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut runtime := 0
  let mut referenced : NameSet := ∅
  for m in names do
    unless belongs m do throw <| IO.userError s!"Unknown project module {m}"
    let f ← findOLean m
    let mut files := #[f]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let extra := level.adjustFileName f
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"No module data for {m}"
    for i in data.imports do
      if belongs i.module then
        unless names.contains i.module do
          throw <| IO.userError s!"Missing local import {i.module}"
        referenced := referenced.insert i.module
      else if !base.any (fun j => j.module == i.module) then
        base := base.push {module := i.module}
    for ci in data.constants do
      -- The compiler produces runtime companions for recursive definitions.
      -- They stay out of the replay environment, so no proof can rely on them.
      let companion := ci.name.toString.endsWith "._unsafe_rec" ||
        ci.name.toString.endsWith "._impl"
      if (ci.isUnsafe || ci.isPartial) && companion then
        runtime := runtime + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Uncheckable local declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom {ci.name}"
      if let some prev := decls[ci.name]? then
        unless prev == ci do
          throw <| IO.userError s!"Inconsistent duplicate {ci.name}"
      decls := decls.insert ci.name ci
  for m in names do
    unless m == `PlanarWords || referenced.contains m do
      throw <| IO.userError s!"Unreferenced module {m}"
  IO.println s!"Read {names.length} local modules including the import root."
  IO.println s!"Omitted {runtime} compiler-generated runtime companions ending in _unsafe_rec or _impl."
  IO.println s!"Loading {base.size} direct external imports."
  let external ← importModules base {}
  for m in external.header.moduleNames do
    if belongs m then throw <| IO.userError s!"Local module {m} present before replay"
  IO.println s!"Replaying {decls.size} declarations against the external environment."
  let checked ← external.toKernelEnv.replay decls
  for (n, _) in decls.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
  IO.println "Combined Lean kernel replay passed."
  -- Inspect the transitive dependency graph of the declarations the
  -- kernel has just accepted. Read bodies in the kernel environment.
  let mut seen : NameSet := ∅
  let mut axs : NameSet := ∅
  let mut todo := decls.toList.map Prod.fst
  while !todo.isEmpty do
    let n := todo.headD .anonymous
    todo := todo.drop 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checked.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    if let .axiomInfo _ := ci then axs := axs.insert n
    for used in ci.getUsedConstantsAsSet do
      if !seen.contains used then todo := used :: todo
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  IO.println s!"Transitive axiom dependencies of all replayed declarations: {axs.toList}."
  for n in axs do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
