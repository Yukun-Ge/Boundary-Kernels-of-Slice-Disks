import Lean

/-!
A separate client comparing the module-wise count in Audit.lean with
the name-indexed count in Replay.lean. Check repeated proof terms.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `BoundaryKernels}] {} 0
  let mut count := 0
  let mut total := 0
  let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
  let data := src.header.moduleNames.zip src.header.moduleData
  let own := data.filter fun x => x.1 == `BoundaryKernels || x.1.toString.startsWith "BoundaryKernels."
  for (mn,md) in own do
      count := count+1
      for c in md.constants.filter (fun u => !(u.isUnsafe || u.isPartial)) do
        total := total+1
        if let some (first,p) := seen[c.name]? then
          IO.println s!"Repeated name {c.name} in {first} and {mn}."
          IO.println s!"Equal parameters: {p.levelParams == c.levelParams}. Equal types: {p.type == c.type}. Equal bodies: {p.value? true == c.value? true}."
          let isSame := match p,c with
            | .thmInfo a, .thmInfo b => a == b
            | .defnInfo a, .defnInfo b => a == b
            | _ , _ => false
          unless isSame do throw <| IO.userError "Nonidentical records"
          IO.println "The complete repeated declaration records compare equal."
        seen := seen.insert c.name (mn,c)
  IO.println s!"{count} modules, {total} safe entries, {seen.size} distinct safe names."
  unless count == 252 && total == 6612 && seen.size == 6611 do
    throw <| IO.userError "Inventory differs from the archived run"

