import MainTheorems
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Inspect the freshly compiled review theorems. Each traversal starts
with an empty state so that one proof cannot satisfy another's checks. -/

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let checks := #[
    (``MainTheoremReview.partI,
      #[``FixedMass.fixed_mass_v9_uniform,
        ``FixedMass.ae_fixedMassCanonicalIndependentLimitNative_tensor]),
    (``MainTheoremReview.partII,
      #[``Critical.Paper.Edition.theorem_1_1, ``Critical.orderSample_physical]),
    (``MainTheoremReview.previousPartII,
      #[``Critical.Shape.introduction, ``Critical.Shape.universality])]
  for (name, required) in checks do
    let some (.thmInfo _) := env.find? name
      | throwError m!"Expected a theorem named {name}"
    let (_, deps) := ((CollectAxioms.collect name).run env).run {}
    for ax in deps.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    for dep in required do
      unless deps.visited.contains dep do
        throwError m!"Missing dependency {dep} in {name}"
    logInfo m!"Verified {name} with axioms {deps.axioms}"
