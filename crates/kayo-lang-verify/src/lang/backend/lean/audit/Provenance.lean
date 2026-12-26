structure KayoTrusted where
  env : Environment
  modules : Std.HashSet Name
  stdlib : System.FilePath

def kayoTrusted (env : Environment) : IO KayoTrusted := do
  let lib ← getLibDir (← getBuildDir)
  unless (← searchPathRef.get) == [lib] do
    throw <| IO.userError "unexpected search path for trusted imports"
  let stdlib ← IO.FS.realPath lib
  let stdlibPrefix := stdlib.toString ++ System.FilePath.pathSeparator.toString
  let mut modules := Std.HashSet.ofList [`Init, `Std, `Lean]
  let mut found := 0
  for i in [:env.header.moduleNames.size] do
    let idx := env.header.moduleNames.size - 1 - i
    let m := env.header.moduleNames[idx]!
    if modules.contains m then
      unless (← IO.FS.realPath (← findOLean m)).toString.startsWith stdlibPrefix do
        throw <| IO.userError s!"untrusted toolchain module {m}"
      found := found + 1
      for imp in env.header.moduleData[idx]!.imports do
        modules := modules.insert imp.module
  unless found == modules.size do
    throw <| IO.userError "incomplete standard library imports"
  return ⟨env, modules, stdlib⟩

structure KayoModuleOrigin where
  path : System.FilePath
  canonical : System.FilePath
  standard : Bool

def kayoCheckOrigins (trusted : KayoTrusted) (env : Environment) : IO (Array KayoModuleOrigin) := do
  let stdlib := trusted.stdlib
  let stdlibPrefix := stdlib.toString ++ System.FilePath.pathSeparator.toString
  let mut origins := Array.emptyWithCapacity env.header.moduleNames.size
  let mut bad : Array String := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let path ← findOLean m
    let canonical ← IO.FS.realPath path
    let standard := canonical.toString.startsWith stdlibPrefix
    origins := origins.push ⟨path, canonical, standard⟩
    if !standard then
      if trusted.modules.contains m then
        throw <| IO.userError s!"rejected package: shadowed toolchain module {m} at {canonical}"
      for c in data.constNames do
        if let some idx := trusted.env.getModuleIdxFor? c then
          let expected := trusted.env.header.moduleNames[idx]!
          unless trusted.modules.contains expected do continue
          let some actual := env.getModuleIdxFor? c
            | throw <| IO.userError s!"missing owner of {c}"
          if bad.size < 100 then
            bad := bad.push s!"{c} in {env.header.moduleNames[actual]!} from {canonical}, expected {expected}"
  unless bad.isEmpty do
    throw <| IO.userError s!"rejected package: untrusted standard declarations: {bad}"
  return origins
