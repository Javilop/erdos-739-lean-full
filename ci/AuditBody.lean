
open Lean Elab Command

-- Collect axioms of every local declaration; fail on anything non-standard
-- outside `*.Stubs` modules.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [`E739, `ForcingToolkit]
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  let mut stub : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless roots.contains mod.getRoot do continue
    if n.isInternal then continue
    count := count + 1
    let axs ← collectAxioms n
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      let line := s!"{mod}: {n} uses {extra}"
      if mod.getString! == "Stubs" then stub := stub.push line else bad := bad.push line
  logInfo m!"audited {count} local declarations; {stub.size} in Stubs modules use extra axioms; {bad.size} violations"
  for l in stub do logInfo m!"STUB {l}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
