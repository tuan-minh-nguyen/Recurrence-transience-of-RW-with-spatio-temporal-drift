import Lean
import SpatioTemporalDrift
import StatementCheck

/-! Checks of the restatements in `StatementCheck/`, run by `scripts/check_statements.sh`.

For each restatement of a theorem or lemma of the paper:

* no constant of this repository occurs in the statement, so that it is a statement about Mathlib;
* its proof uses the corresponding theorem of the library;
* the only axioms are `propext`, `Classical.choice` and `Quot.sound`. -/

open Lean Elab Command

/-- The restatements and the theorems of the library from which they are obtained. -/
def restatements : List (Name × Name) :=
  [(`StatementCheck.theorem_1_1, `SpatioTemporalDrift.recurrence),
   (`StatementCheck.theorem_1_2, `SpatioTemporalDrift.transience),
   (`StatementCheck.lemma_2_1, `SpatioTemporalDrift.exists_diffusiveTime_lt_top),
   (`StatementCheck.lemma_2_2, `SpatioTemporalDrift.exists_interval_exit),
   (`StatementCheck.lemma_3_1, `SpatioTemporalDrift.exists_one_trial),
   (`StatementCheck.lemma_3_2, `SpatioTemporalDrift.exists_escape)]

/-- Is the constant declared in this repository? -/
def isProject (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i =>
    let root := (env.header.moduleNames[i.toNat]!).getRoot
    root == `SpatioTemporalDrift || root == `StatementCheck
  | none => true

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  for (r, t) in restatements do
    match env.find? r with
    | some (.thmInfo info) =>
      for c in info.type.getUsedConstants do
        if isProject env c then
          failures := failures.push m!"{r}: the statement contains the project constant {c}"
      if !info.value.getUsedConstants.contains t then
        failures := failures.push m!"{r}: the proof does not use {t}"
      for a in ← liftCoreM (collectAxioms r) do
        if !standard.contains a then failures := failures.push m!"{r}: uses the axiom {a}"
    | _ => failures := failures.push m!"{r}: no such theorem"
  if failures.isEmpty then
    logInfo m!"RESTATEMENTS OK ({restatements.length}: Mathlib-only statements, proved from the \
      library, standard axioms)"
  else
    throwError MessageData.joinSep failures.toList "\n"
