import Lean
import SpatioTemporalDrift
import StatementCheck

/-! The axiom scan, run by `scripts/check_all.sh`.

For every constant of this repository we collect the axioms on which it depends. The scan fails if
one of them is not `propext`, `Classical.choice` or `Quot.sound`; in particular it finds every
`sorry`. It also reports the two main theorems separately. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut constants := 0
  let mut theorems := 0
  for (c, info) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    let root := (env.header.moduleNames[i.toNat]!).getRoot
    unless root == `SpatioTemporalDrift || root == `StatementCheck do continue
    constants := constants + 1
    if info matches .thmInfo _ then theorems := theorems + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless standard.contains a do bad := bad.push (c, a)
  if constants == 0 then throwError "the scan found no constants"
  for main in [`SpatioTemporalDrift.recurrence, `SpatioTemporalDrift.transience] do
    unless env.contains main do throwError m!"{main} is missing"
  unless bad.isEmpty do throwError m!"other axioms are used: {bad}"
  logInfo m!"AXIOMS OK ({constants} constants, {theorems} of them theorems)"
#print axioms SpatioTemporalDrift.recurrence
#print axioms SpatioTemporalDrift.transience
