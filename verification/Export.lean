import LeanExport.Basic

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `VLFProof }] {} (level := .private)
  let mut targets : Array Name := #[]
  let mut projectModules : NameSet := {}
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[index.toNat]!
    unless (`VLFProof).isPrefixOf owner do continue
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"Unsafe or partial project declaration: {name}"
    targets := targets.push name
    projectModules := projectModules.insert owner
  unless targets.size > 0 do throw <| IO.userError "No VLF declarations found"
  let sorted := targets.toList.mergeSort Name.quickLt
  (← IO.getStderr).putStrLn s!"Exporting all {targets.size} distinct project declarations from {projectModules.toList.length} modules with transitive dependencies."
  IO.FS.writeFile ".lake/fresh-nanoda-targets.txt" (String.intercalate "\n" (sorted.map fun n => n.toString (escape := false)) ++ "\n")
  LeanExport.dumpEnv env (some sorted)


