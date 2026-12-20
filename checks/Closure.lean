import Lean.Elab.ParseImportsFast
import Std.Data.HashSet

/- Count every local source file reached by the exact module in the comparator.
The checker uses Lake's header parser. No generated files or Mathlib sources count. -/
open Lean

def main (args : List String) : IO Unit := do
  let paths := args.filter fun arg => arg != "--list" && arg != "--lower"
  if paths.length > 1 || paths.any (fun arg => arg.startsWith "--") then
    throw <| IO.userError "Usage: Closure.lean [directory] [--list] [--lower]"
  let base := System.FilePath.mk (paths.headD ".")
  let mut todo := if args.contains "--lower" then [`OAI.NumberTheory.BSD.RADCOM.Join.Part24]
                  else [`OAI.NumberTheory.BSD.WeakBSD]
  let mut seen : Std.HashSet Name := {}
  let mut lines := 0
  let mut bytes := 0
  while let m :: ms := todo do
    todo := ms
    if seen.contains m then continue
    seen := seen.insert m
    let file := m.toString.replace "." "/" ++ ".lean"
    let src ← IO.FS.readFile (base / file)
    let hdr ← parseImports' src file
    let mut n := 0
    for c in src.toUTF8 do
      if c == 10 then n := n + 1
    if !src.isEmpty && !src.endsWith "\n" then n := n + 1
    lines := lines + n
    bytes := bytes + src.utf8ByteSize
    if args.contains "--list" then IO.println file
    for dep in hdr.imports do
      if dep.module.getRoot == `OAI then
        todo := dep.module :: todo
      else if ![`Mathlib, `Lean, `Std, `Init].contains dep.module.getRoot then
        throw <| IO.userError s!"Unexpected dependency {dep.module} in {file}"
  IO.eprintln s!"{seen.size} project modules, {lines} lines, {bytes} bytes"
