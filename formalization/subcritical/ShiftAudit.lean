import FixedMass.ShiftFromMain
import Lean.Util.CollectAxioms

#check @FixedMass.fixed_mass_counterterm_shift
#print FixedMass.shiftedCounterterm
#print FixedMass.shiftCorrection
#print FixedMass.translatedKernelLaw
#print axioms CountertermShift.integral_weight_sq
#print axioms CountertermShift.eventually_integral_weight_sq_le
#print axioms FixedMass.tendsto_shifted_kernel
#print axioms FixedMass.tendsto_shifted_native_probe
#print axioms FixedMass.fixed_mass_counterterm_shift

open Lean in
run_cmd do
  let env ← getEnv
  let (_, deps) := ((CollectAxioms.collect ``FixedMass.fixed_mass_counterterm_shift).run env).run {}
  -- Check the second moment separately. The kernel proof uses truncation.
  let (_, checked) :=
    ((CollectAxioms.collect ``CountertermShift.eventually_integral_weight_sq_le).run env).run deps
  for a in checked.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError m!"Unexpected axiom {a}"
  for n in #[``FixedMass.fixed_mass_v9_uniform,
             ``FixedMass.ae_fixedMassCanonical_inverse,
             ``FixedMass.tendsto_shifted_kernel,
             ``FixedMass.translate_limit_kernel,
             ``FixedMass.translate_gaussian_coefficients,
             ``CountertermShift.tendsto_weighted_integral,
             ``FixedMass.integral_inverseVersion_shift_counterterm,
             ``FixedMass.tendsto_shifted_native_probe,
             ``FixedMass.tendsto_shiftProjection,
             ``FixedMass.tendsto_counterterm_shift] do
    unless deps.visited.contains n do
      throwError m!"Missing dependency {n}"
    logInfo m!"Verified dependency {n}"
