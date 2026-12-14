import Subcritical
import Lean.Util.CollectAxioms

/-! Standalone audit. Run after building Subcritical. The theorem statements,
their explicit inputs, the kernel dependencies, and the observable formulas
are separate checks. -/

#print FixedMass.TalentiSharpSobolev4
#check @FixedMass.sobolev_four_of_weak_gradient
example : FixedMass.TalentiSharpSobolev4 := FixedMass.talenti_sharp_sobolev_four
#print axioms FixedMass.talenti_sharp_sobolev_four
#print axioms FixedMass.sobolev_four_of_weak_gradient
#check @FixedMass.sobolev_four_best_constant
#check @FixedMass.exists_talenti_near_optimizer
#print axioms FixedMass.sobolev_four_best_constant
#print axioms FixedMass.exists_talenti_near_optimizer
#check @FixedMass.fixed_mass_v9_main
#check @FixedMass.fixed_mass_v9_uniform
#print FixedMass.physicalTerminalCountertermAtZero
#print FixedMass.fixedMassOperator
#print FixedMass.IsDomainInverse
#print FixedMass.normalizedKernel
#check @FixedMass.ae_fixedMassCanonicalObservedNative_noise
#check @FixedMass.ae_fixedMassCanonicalIndependentLimitNative_noise
#check @FixedMass.ae_fixedMassCanonicalObservedNative_tensor
#check @FixedMass.ae_fixedMassCanonicalIndependentLimitNative_tensor
#check @FixedMass.ae_unitTorusNativeGreenProduct
#print axioms FixedMass.fixed_mass_v9_main
#print axioms FixedMass.fixed_mass_v9_uniform
#print axioms FixedMass.exists_fixedMassUniversalNoise
#print axioms FixedMass.fixedMassCanonicalIndependentLimitNativeLaw_pullback
#print axioms FixedMass.ae_fixedMassCanonicalObservedNative_noise
#print axioms FixedMass.ae_fixedMassCanonicalIndependentLimitNative_noise
#print axioms FixedMass.ae_fixedMassCanonicalObservedNative_tensor
#print axioms FixedMass.ae_fixedMassCanonicalIndependentLimitNative_tensor
#print axioms FixedMass.ae_unitTorusNativeGreenProduct

open Lean in
run_cmd do
  let env ← getEnv
  for thm in #[``FixedMass.fixed_mass_v9_main, ``FixedMass.fixed_mass_v9_uniform] do
    let some info := env.find? thm | throwError m!"Missing theorem {thm}"
    if info.type.getUsedConstants.contains ``FixedMass.TalentiSharpSobolev4 then
      throwError m!"Unresolved analytic input in {thm}"
  let (_, deps) := ((CollectAxioms.collect ``FixedMass.fixed_mass_v9_uniform).run env).run {}
  for thm in #[``FixedMass.fixed_mass_v9_uniform, ``FixedMass.sobolev_four_best_constant,
      ``FixedMass.exists_talenti_near_optimizer] do
    let (_, result) := ((CollectAxioms.collect thm).run env).run deps
    for n in result.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError m!"Unexpected axiom {n} in {thm}"
  for n in #[``FixedMass.fixed_mass_v9_main,
      ``FixedMass.talenti_sharp_sobolev_four,
      ``FixedMass.talenti_of_smooth_compact,
      ``FixedMass.sobolev_four_extend,
      ``FixedMass.talenti_fourth_fatou,
      ``FixedMass.talenti_smooth_four,
      ``FixedMass.talentiSmooth_of_box,
      ``FixedMass.talentiWeight_three,
      ``FixedMass.talentiWeight_four,
      ``FixedMass.talenti_box_bound,
      ``FixedMass.talentiBoxBound_of_transport,
      ``FixedMass.talentiPointwise,
      ``FixedMass.talentiFlux,
      ``FixedMass.exists_talentiTransport,
      ``FixedMass.exists_talentiLine,
      ``FixedMass.exists_fixedMassUniversalNoise,
      ``FixedMass.fixedMassCanonicalObservedNativeLaw_pullback,
      ``FixedMass.fixedMassCanonicalIndependentLimitNativeLaw_pullback,
      ``FixedMass.physicalTerminalCountertermAtZero_whiteNoise_pullback,
      ``FixedMass.exists_physicalFixedMass_geometric_parameters_v9,
      ``FixedMass.exists_eventually_physicalTerminalOrdinary_beforeMargin_uniform,
      ``FixedMass.exists_eventually_physicalTerminalMarked_activation_half_of_highZoom,
      ``FixedMass.exists_physicalTerminalMarked_highZoom_no_failure,
      ``FixedMass.rareOrdinary_form_domain_of_all_sources,
      ``FixedMass.RareRayleighScales.highZoom_form_bounds_of_marked_limit_equations,
      ``FixedMass.rareRayleigh_boundedZoom_physical_smooth,
      ``FixedMass.rareProfile_gradient_coercivity,
      ``FixedMass.exists_eventually_physicalTerminalShooting_bounded_inputs,
      ``FixedMass.exists_geometricTerminalUnmarkedSelectionData_of_bounded_ordinary_continuation_weak_cutoff,
      ``FixedMass.exists_physical_tuned_counterterm_of_bounded_continuation_with_mean_prefix_terminal_data,
      ``FixedMass.exists_physicalTerminalOrdinaryStatistics_of_continuation_history,
      ``FixedMass.geometricTerminalContinuationAndMixedData_of_unmarked_with_rate,
      ``FixedMass.activationProbability_eq_zero,
      ``FixedMass.physicalTerminalMeanClock_weighted_le,
      ``FixedMass.ae_fixedMassInverseVersion_microscopicNoise,
      ``FixedMass.canonical_counterterm_and_native_strong_law_of_chosen_unmarked_continuation_history] do
    if deps.visited.contains n then
      logInfo m!"Verified dependency {n}"
    else
      logError m!"Missing dependency {n}"
