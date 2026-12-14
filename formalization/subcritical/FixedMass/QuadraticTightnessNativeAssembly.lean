import FixedMass.DistributionNativeLaw
import FixedMass.QuadraticTightnessBoundaryPhysical
import FixedMass.QuadraticTightnessCanonical

/-!
# Canonical assembly with the original boundary proved

The remaining comparison data start at the nonreal phase of the original
operator. They express the screening, modified real-boundary, terminal
and cumulant estimates in the manuscript.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Comparisons starting at the nonreal original phase. The cumulants
are those of the effective observation itself. -/
structure PhaseContinuationInput {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (originalComplex : ι → ℂ) (variance : ℝ) where
  modifiedComplex : ι → ℂ
  modifiedReal : ι → Ω → ℝ
  effective : ι → Ω → ℝ
  screeningError : ι → ℝ
  modifiedBoundaryError : ι → ℝ
  terminalError : ι → ℝ
  terminalGood : ι → Set Ω
  screening : ∀ᶠ i in l, ‖originalComplex i - modifiedComplex i‖ ≤ screeningError i
  modified_boundary : ∀ᶠ i in l,
    ‖modifiedComplex i - testedCharacteristic P (modifiedReal i) 1‖ ≤ modifiedBoundaryError i
  measurable_modifiedReal : ∀ i, Measurable (modifiedReal i)
  measurable_terminalGood : ∀ i, MeasurableSet (terminalGood i)
  terminal : ∀ᶠ i in l, 0 ≤ terminalError i ∧ ∀ ω ∈ terminalGood i,
    |modifiedReal i ω - effective i ω| ≤ terminalError i
  screening_rate : Tendsto screeningError l (𝓝 0)
  modified_rate : Tendsto modifiedBoundaryError l (𝓝 0)
  terminal_rate : Tendsto terminalError l (𝓝 0)
  terminal_bad_rate : Tendsto (fun i ↦ (P (terminalGood i)ᶜ).toReal) l (𝓝 0)
  measurable_effective : ∀ i, Measurable (effective i)
  integrable_effective : ∀ i k, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

def PhaseContinuationInput.withOriginal
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {original originalComplex : ι → ℂ} {v : ℝ}
    (h : PhaseContinuationInput P l originalComplex v)
    (hBoundary : Tendsto (fun i ↦ ‖original i - originalComplex i‖) l (𝓝 0)) :
    PhaseInput P l original v where
  originalComplex := originalComplex
  modifiedComplex := h.modifiedComplex
  modifiedReal := h.modifiedReal
  effective := h.effective
  originalBoundaryError := fun i ↦ ‖original i - originalComplex i‖
  screeningError := h.screeningError
  modifiedBoundaryError := h.modifiedBoundaryError
  terminalError := h.terminalError
  terminalGood := h.terminalGood
  original_boundary := Eventually.of_forall fun _ ↦ le_rfl
  screening := h.screening
  modified_boundary := h.modified_boundary
  measurable_modifiedReal := h.measurable_modifiedReal
  measurable_terminalGood := h.measurable_terminalGood
  terminal := h.terminal
  original_rate := hBoundary
  screening_rate := h.screening_rate
  modified_rate := h.modified_rate
  terminal_rate := h.terminal_rate
  terminal_bad_rate := h.terminal_bad_rate
  measurable_effective := h.measurable_effective
  integrable_effective := h.integrable_effective
  first := h.first
  second := h.second
  higher := h.higher

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

/-- The two comparison families after the proved original real-axis
boundary step. Both have a fixed nonreal original phase. -/
structure CanonicalPhaseContinuationInputs (C : ℝ → ℝ) where
  diagonal : ∀ f : UnitTorusRapidCoefficientSpace,
    PhaseContinuationInput (p : Measure Ω) cutoffFilter
      (canonicalOriginalDiagonalComplexPhase p W φ m hm strength C f)
      (jointVariance (beta strength) 0 (unitTorusRapidPhysicalProbe m hm f).greenTest)
  mixed : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      PhaseContinuationInput (p : Measure Ω) cutoffFilter
        (canonicalOriginalComplexPhase p W W' hind φ m hm strength C t)
        (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

def CanonicalPhaseContinuationInputs.toPhysicalPhaseInputs {C : ℝ → ℝ}
    (h : CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C)
    (hstrength : 0 < strength) :
    CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C where
  diagonal := by
    dsimp only
    intro f
    exact (h.diagonal f).withOriginal
      (canonicalOriginalDiagonalBoundary_tendsto p W φ m hm strength hstrength C f)
  mixed := by
    dsimp only
    intro n t ht
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    have hOrig := canonicalOriginalBoundary_tendsto p W W' hind φ m hm strength hstrength C t ht
    change Tendsto (fun ε ↦
      ‖charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t -
        canonicalOriginalComplexPhase p W W' hind φ m hm strength C t ε‖) cutoffFilter (𝓝 0) at hOrig
    simp_rw [M.original_phase C] at hOrig
    exact (h.mixed n t ht).withOriginal hOrig

/-- Counterterm shooting and canonical strong-dual convergence with the
original boundary estimate and inverse validity proved internally. -/
theorem canonical_counterterm_and_strong_law_of_phase_continuation
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (hPhases : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
      CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusStrongJointDistribution := ⟨rfl⟩
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(p : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
          (M.realInverse C ε ω)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter
        (fun ε ↦ continuous_unitTorusStrongDistribution.measurable.comp (M.measurable_observed C ε))
        (continuous_unitTorusStrongDistribution.measurable.comp M.measurable_limit) :=
  canonical_counterterm_and_strong_law_of_physical_phase_inputs hm φ W W' hind hstrength hcrit tuning
    (fun ν hν γ hγ hBudget C hC ↦
      (hPhases ν hν γ hγ hBudget C hC).toPhysicalPhaseInputs hm φ W W' hind hstrength)

/-- The native derivative-based strong-dual law for a fixed counterterm,
starting with comparisons at the nonreal original phase. -/
theorem canonicalNativeStrongLaw_tendsto_of_phase_continuation
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (h : CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    PAM4D.ConvergesInLaw p cutoffFilter
      (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
        (M.measurable_observed C ε))
      (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) :=
  canonicalNativeStrongLaw_tendsto_of_physical_phase_inputs hm φ W W' hind hstrength hcrit C
    (h.toPhysicalPhaseInputs hm φ W W' hind hstrength)

/-- Counterterm shooting yields the actual joint law in the strong duals
of the physical derivative-based smooth test spaces, with the original
boundary estimate and inverse validity supplied by the formalized proofs. -/
theorem canonical_counterterm_and_native_strong_law_of_phase_continuation
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (hPhases : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
      CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(p : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
          (M.realInverse C ε ω)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
          (M.measurable_observed C ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) :=
  canonical_counterterm_and_native_strong_law_of_physical_phase_inputs hm φ W W' hind
    hstrength hcrit tuning (fun ν hν γ hγ hBudget C hC ↦
      (hPhases ν hν γ hγ hBudget C hC).toPhysicalPhaseInputs hm φ W W' hind hstrength)

end
end FixedMass
