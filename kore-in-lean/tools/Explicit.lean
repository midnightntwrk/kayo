import tools.Controls

open KoreLean

def explicitChecks : IO Unit := do
  for (name, root, expected) in [
      ("c12701-onevalue-written-twice-in-or", "M", [r#"Lblc{}(\dv{SortN{}}("3"))"#]),
      ("c7842-naming3-r7a02-schema-reverse-edge", "M", []),
      ("c8110-naming4-unit-void", "M", []),
      ("c5906-krules2-t13-walked-link-one-value", "", ["Lbld{}()"])] do
    let (text,defaultRoot,start) ← readControl name
    let .answer (.finals fs) true :=
      CLI.evaluate text (if root.isEmpty then defaultRoot else root) start [] (some 200) true
      | throw (IO.userError name)
    unless fs.map Printer.pattern == expected do throw (IO.userError name)
  let name := "c4948-ovlfix-everyf2-general-least-nomodel"
  let (text,root,start) ← readControl name
  let .answer (.noModel ids) true := CLI.evaluate text root start [] (some 200) true
    | throw (IO.userError name)
  unless ids.entries == ["kk:t836-written-facts-no-denotation"] do throw (IO.userError name)
