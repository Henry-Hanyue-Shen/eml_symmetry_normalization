import EML
import Main
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ =>
      if (name.toString.startsWith "EML." || name.toString.startsWith "EMLExt." || name.toString.startsWith "KAEML.") then names.push name else names
    | _ => names
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Disallowed axiom {ax} in EML, EMLExt and KAEML proof closure"
  for name in names do
    logInfo m!"EML_AUDIT_ROOT {name}"
  logInfo m!"EML_AUDIT_AXIOMS {state.axioms}"
  logInfo m!"EML_AUDIT_ROOT_COUNT {names.size}"
