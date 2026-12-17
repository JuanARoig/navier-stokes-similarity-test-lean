import Lean.Replay

/-! Replay a topologically sorted list of ordinary, non-module Lean files
over the pinned Mathlib environment. Use kernel lookup on the replay result.
Only the kernel's constants table includes the newly replayed declarations.
Like LeanChecker this reuses Lean's own kernel. -/
open Lean

private def identical (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo u, .thmInfo v => u == v
  | .defnInfo u, .defnInfo v => u == v
  | .opaqueInfo u, .opaqueInfo v => u == v
  | _, _ => false

unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a module list")
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile file).splitOn "\n").filter (· != "")
  Lean.withImportModules #[{module := `Mathlib}] {} fun base => do
    let mut diff : Std.HashMap Name ConstantInfo := {}
    let mut seen : NameSet := {}
    let mut skipped := 0
    let mut same := 0
    let mut variants := 0
    for name in names do
      let f ← findOLean name.toName
      if ← (OLeanLevel.server.adjustFileName f).pathExists then
        throw (IO.userError s!"unexpected split module: {name}")
      let parts ← readModuleDataParts #[f]
      let some (data, _) := parts[0]? | throw (IO.userError s!"missing olean: {name}")
      for imp in data.imports do
        unless seen.contains imp.module || base.header.moduleNames.contains imp.module do
          throw (IO.userError s!"missing import {imp.module} of {name}")
      seen := seen.insert name.toName
      for ci in data.constants do
        let n := ci.name
        if ci.isAxiom then throw (IO.userError s!"extra axiom: {n}")
        if ci.isUnsafe || ci.isPartial then
          IO.println s!"Excluded by Lean replay (unsafe or partial): {n}"
          skipped := skipped + 1
          continue
        if let some prev := diff[n]? <|> base.find? n then
          if identical prev ci then
            same := same + 1
            continue
          -- Lean accepts shared theorem names with matching statements even
          -- if their proofs differ. Also check each alternate proof body as a
          -- separate theorem, leaving its type and value unchanged.
          let .thmInfo a := prev | throw (IO.userError s!"duplicate non-theorem: {n}")
          let .thmInfo b := ci | throw (IO.userError s!"duplicate non-theorem: {n}")
          unless a.name == b.name && a.type == b.type &&
              a.levelParams == b.levelParams && a.all == b.all && b.all == [n] do
            throw (IO.userError s!"duplicate theorem signature mismatch: {n}")
          let fresh := Name.num `ReplayedAlternative variants
          if diff.contains fresh || (base.find? fresh).isSome then
            throw (IO.userError s!"audit name collision: {fresh}")
          IO.println s!"Extra proof of {n} from {name} replayed as {fresh}"
          diff := diff.insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
          variants := variants + 1
          continue
        diff := diff.insert n ci
    if diff.isEmpty then throw (IO.userError "empty verification")
    IO.println s!"{names.length} modules. Replaying {diff.size} declarations beyond Mathlib. Excluded {skipped}. Identical repeats {same}."
    if variants > 0 then IO.println s!"Original distinct declarations {diff.size - variants}. Alternate proofs {variants}."
    let kernel := (← base.replay diff).toKernelEnv
    for (n, _) in diff do
      unless (kernel.find? n).isSome do throw (IO.userError s!"missing replayed declaration: {n}")
    IO.println s!"Kernel replay passed. Found all {diff.size} declarations."
