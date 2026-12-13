import EMLExt.Expressions
import EMLExt.Differential
import EMLExt.GlobalFamily
import EMLExt.FrequencyWindows
import EMLExt.FrequencyRobust

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "EMLExt." && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "Unexpected axiom {ax} in {name}"
      count := count + 1
  logInfo m!"EMLExt transitive axiom audit PASS: {count} theorem declarations; standard three axioms only."
