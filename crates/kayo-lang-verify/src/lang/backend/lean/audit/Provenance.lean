def kayoTrusted (stdlib : System.FilePath) : IO Environment := do
  let saved ← searchPathRef.get
  try
    searchPathRef.set [stdlib]
    importModules #[{module := `Init}, {module := `Std}, {module := `Lean}] {} (loadExts := false)
  finally
    searchPathRef.set saved

structure KayoModuleOrigin where
  path : System.FilePath
  canonical : System.FilePath
  standard : Bool

def kayoCheckOrigins (env : Environment) : IO (Array KayoModuleOrigin) := do
  let stdlib ← IO.FS.realPath ((← getBuildDir) / "lib" / "lean")
  let trusted ← kayoTrusted stdlib
  let trustedModules := Std.HashSet.ofArray trusted.header.moduleNames
  let stdlibPrefix := stdlib.toString ++ System.FilePath.pathSeparator.toString
  let mut origins := Array.emptyWithCapacity env.header.moduleNames.size
  let mut bad : Array String := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let path ← findOLean m
    let canonical ← IO.FS.realPath path
    let standard := canonical.toString.startsWith stdlibPrefix
    origins := origins.push ⟨path, canonical, standard⟩
    if !standard then
      if trustedModules.contains m then
        throw <| IO.userError s!"rejected package: shadowed toolchain module {m} at {canonical}"
      for c in data.constNames do
        if let some idx := trusted.getModuleIdxFor? c then
          let expected := trusted.header.moduleNames[idx]!
          let some actual := env.getModuleIdxFor? c
            | throw <| IO.userError s!"missing owner of {c}"
          if bad.size < 100 then
            bad := bad.push s!"{c} in {env.header.moduleNames[actual]!} from {canonical}, expected {expected}"
  unless bad.isEmpty do
    throw <| IO.userError s!"rejected package: untrusted standard declarations: {bad}"
  return origins
