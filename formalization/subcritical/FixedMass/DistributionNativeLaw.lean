import FixedMass.DistributionNativeTopology
import FixedMass.QuadraticTightnessCanonical

/-!
# Canonical law in the native distribution spaces

The continuous Fourier realization takes the previously constructed
joint laws to the strong duals of the actual periodic smooth functions.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev UnitTorusNativeStrongJointDistribution :=
  (UnitTorusNativeTestSpace →L[ℝ] ℝ) × (UnitTorusNativeKernelTestSpace →L[ℝ] ℝ)

local instance : MeasurableSpace UnitTorusNativeStrongJointDistribution :=
  borel UnitTorusNativeStrongJointDistribution

local instance : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

/-- The native derivative-based strong duals carry the joint law of the
same canonical observed and limiting fields. -/
theorem canonicalNativeStrongLaw_tendsto_of_physical_phase_inputs
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (h : CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter
      (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
        (M.measurable_observed C ε))
      (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) :=
  (canonicalLaw_tendsto_of_physical_phase_inputs hm φ W W' hind hstrength hcrit C h).map
    continuous_unitTorusJointNativeStrongDistribution

/-- Under the physical phase comparison inputs for the tuned counterterm,
the almost-sure inverse and the joint law use that same counterterm. The
limit is in the strong distribution spaces on the two physical tori. -/
theorem canonical_counterterm_and_native_strong_law_of_physical_phase_inputs
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (hPhases : ∀ ν ∈ Set.Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Set.Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
      CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Set.Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(p : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
          (M.realInverse C ε ω)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
          (M.measurable_observed C ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  obtain ⟨ν, γ, C, hν, hγ, hBudget, hTuned, hInverse, _⟩ :=
    canonical_counterterm_and_strong_law_of_physical_phase_inputs hm φ W W' hind
      hstrength hcrit tuning hPhases
  exact ⟨ν, γ, C, hν, hγ, hBudget, hTuned, hInverse,
    canonicalNativeStrongLaw_tendsto_of_physical_phase_inputs hm φ W W' hind hstrength hcrit C
      (hPhases ν hν γ hγ hBudget C hTuned)⟩

end FixedMass
