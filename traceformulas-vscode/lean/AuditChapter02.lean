import Volume01.A.chapters.Chapter02.sections.Section01.Formalization
import Lean.Util.CollectAxioms

/-! Audit the implemented Section 2.1 declarations and their kernel axiom dependencies. -/

set_option autoImplicit false

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let text := name.toString
    if (text.startsWith "TraceFormulas." ||
        text.startsWith "_private.TraceFormulas." ||
        text.startsWith "_private.Volume01.A.chapters.Chapter02.") &&
        !info.isUnsafe && !info.isPartial then
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Forbidden axiom {axiomName} in {name}"
      let report := Json.mkObj [
        ("declaration", toJson name.toString),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"AXIOM_AUDIT_JSON {report.compress}"
      count := count + 1
  if count == 0 then throwError "No project declarations were audited"
  logInfo m!"AXIOM_AUDIT_CHECKED {count}"
