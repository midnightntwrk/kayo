def kayoTrusted : IO Environment := do
  let stdlib ← IO.FS.realPath ((← getBuildDir) / "lib" / "lean")
  let saved ← searchPathRef.get
  try
    searchPathRef.set [stdlib]
    importModules #[{module := `Init}, {module := `Std}, {module := `Lean}] {} (loadExts := false)
  finally
    searchPathRef.set saved

def kayoCheckOrigins (env : Environment) : IO Unit := do
  let trusted ← kayoTrusted
  let stdlib ← IO.FS.realPath ((← getBuildDir) / "lib" / "lean")
  let mut bad : Array String := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let path ← IO.FS.realPath (← findOLean m)
    let standard := path.toString.startsWith (stdlib.toString ++ System.FilePath.pathSeparator.toString)
    if !standard then
      if trusted.header.moduleNames.contains m then
        throw <| IO.userError s!"rejected package: shadowed toolchain module {m} at {path}"
      for c in data.constNames do
        if let some idx := trusted.getModuleIdxFor? c then
          let expected := trusted.header.moduleNames[idx]!
          let some actual := env.getModuleIdxFor? c
            | throw <| IO.userError s!"missing owner of {c}"
          if bad.size < 100 then
            bad := bad.push s!"{c} in {env.header.moduleNames[actual]!} from {path}, expected {expected}"
  unless bad.isEmpty do
    throw <| IO.userError s!"rejected package: untrusted standard declarations: {bad}"
