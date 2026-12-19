import FixedMass.PhysicalFixedMassV9Uniform
import FixedMass.ShiftProjection

open MeasureTheory PAM4D Filter Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace ShiftKernel := borel _
local instance : BorelSpace ShiftKernel := ⟨rfl⟩
local instance : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- Part I, Section 11.1. Use one centered counterterm for all realizations.
The shift applies to the kernel marginal. The centering condition applies to C alone. -/
theorem fixed_mass_counterterm_shift (φ : UnitTorusMollifier)
    {m strength : ℝ} (hm : 0 < m) (hs : 0 < strength) (hc : strength < lambdaCritical) :
    ∃ C : ℝ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)),
      (∃ (B D c r δ : ℝ) (hD : 0 ≤ D) (hc' : 0 < c) (hr : 1 < r),
        physicalTerminalCountertermAtZero P φ W hm hc' hr hD B δ strength C) ∧
      Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
        (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)) ∧
      ∀ (a : ℝ → ℝ) (d : ℝ), Tendsto a cutoffFilter (𝓝 d) →
      (∀ ε ∈ Ioo (0:ℝ) 1, ∀ᵐ ω ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (shiftedCounterterm strength C a ε)
          (φ.sample W ε ω)) (fixedMassInverseVersion m hm strength ε
          (shiftedCounterterm strength C a ε) (φ.sample W ε ω))) ∧
      Tendsto (fun ε => kernelMarginal (fixedMassCanonicalObservedNativeLaw P φ W hm strength
        (shiftedCounterterm strength C a) ε)) cutoffFilter
        (𝓝 (translatedKernelLaw (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)
          (shiftCorrection m strength d hm))) ∧
      ∀ (F K : UnitTorusNativeTestSpace) (b : BoundedContinuousFunction ℝ ℝ),
        Tendsto (fun ε => ∫ ω, b (inverseProbe φ W hm strength (torusInitialDataL2 F.value)
          (torusInitialDataL2 K.value) ε (shiftedCounterterm strength C a ε) ω) ∂(P : Measure Ω))
          cutoffFilter (𝓝 (∫ x, b (x.2 - d * shiftCoefficient m strength hm
            (torusInitialDataL2 F.value) (torusInitialDataL2 K.value))
            ∂(projectedLaw F K (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength) :
              Measure (ℝ × ℝ)))) := by
  obtain ⟨C,hC⟩ := fixed_mass_v9_uniform φ hm hs hc
  refine ⟨C, ?_⟩
  intro Ω inst P W
  obtain ⟨hCenter, _, hJoint⟩ := hC P W
  refine ⟨hCenter, hJoint, ?_⟩
  intro a d ha
  exact ⟨fun _ hε => ae_fixedMassCanonical_inverse φ W hm hs (shiftedCounterterm strength C a) hε,
    tendsto_shifted_kernel P φ W hm strength C hJoint ha,
    fun F K b => tendsto_shifted_native_probe P φ W hm C F K hs hJoint ha b⟩

end FixedMass
