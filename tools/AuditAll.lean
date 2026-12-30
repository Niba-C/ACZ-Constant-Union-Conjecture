import ACZ.CompleteLiteralAll
import Lean.Util.CollectAxioms

/- Read the compiled project modules only. Generate a TSV including each
   recorded constant (so generated auxiliary declarations are included).
   Reject any project axiom or transitive axiom outside the allowlist. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules := 0
  let mut constants := 0
  let mut theorems := 0
  let mut seen : Array Name := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot != `ACZ then continue
    modules := modules + 1
    IO.println s!"MODULE\t{m}\t{data.constants.size}"
    for c in data.constants do
      let isThm := match c with
        | .thmInfo _ => true
        | _ => false
      if let .axiomInfo _ := c then
        throwError "Project axiom {c.name}"
      constants := constants + 1
      if isThm then theorems := theorems + 1
      let deps ← collectAxioms c.name
      for ax in deps do
        unless permitted.contains ax do
          throwError "Unexpected axiom {ax} in {c.name}"
        unless seen.contains ax do seen := seen.push ax
      IO.println s!"DECL\t{m}\t{c.name}\t{isThm}\t{deps}"
  unless modules == 55 && constants > 0 && theorems > 0 do
    throwError "Incomplete ACZ import or no project theorems"
  IO.println s!"PASS\tmodules={modules}\tconstants={constants}\ttheorem_records={theorems}\tunion={seen}"
