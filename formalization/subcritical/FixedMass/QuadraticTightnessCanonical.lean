import FixedMass.CanonicalCompact
import FixedMass.DistributionDual
import FixedMass.QuadraticTightnessGaussian

/-!
# Canonical law from the physical characteristic-function limits

The inputs are the real resolvent observations of §§9–10 and the Gaussian
Green-test limits. This derives the compactness and weak-law steps in the
Fourier distribution presentation and in the strong continuous dual.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

/-- Diagonal characteristic-function convergence against the actual
normalized resolvent and corresponding Gaussian Green-square test. -/
def CanonicalDiagonalPhaseConvergence (C : ℝ → ℝ) : Prop :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  ∀ f : UnitTorusRapidCoefficientSpace,
    let q := unitTorusRapidPhysicalProbe m hm f
    Tendsto (fun ε ↦ testedCharacteristic (p : Measure Ω)
      (fun ω ↦ normalizedMatrix m strength ε hm (M.realInverse C ε ω) q.test q.test) 1)
      cutoffFilter
      (𝓝 (testedCharacteristic (p : Measure Ω)
        (gaussianProbe W W' (beta strength) 0 q.greenTest) 1))

/-- Characteristic-function convergence of finite nonnegative combinations
of the physical noise observations and the normalized resolvent pairings. -/
def CanonicalMixedPhaseConvergence (C : ℝ → ℝ) : Prop :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
    Tendsto (fun ε ↦ testedCharacteristic (p : Measure Ω)
      (fun ω ↦ ∑ j : Fin n, t j * (W.evaluate (M.probe j).noiseTest ω +
        normalizedMatrix m strength ε hm (M.realInverse C ε ω) (M.probe j).test (M.probe j).test)) 1)
      cutoffFilter
      (𝓝 (centeredGaussianChar
        (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t)) 1))

/-- From the physical diagonal and mixed characteristic-function limits,
the normalized canonical resolvent and original noise converge jointly. -/
theorem canonicalLaw_tendsto_of_physical_phases
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (hDiagonal : CanonicalDiagonalPhaseConvergence (strength := strength) hm φ W W' hind C)
    (hMixed : CanonicalMixedPhaseConvergence (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter (M.measurable_observed C) M.measurable_limit := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  refine canonicalLaw_tendsto_of_phases hm φ W W' hind hstrength hcrit C ?_ ?_
  · dsimp only
    intro f
    change Tendsto (fun ε ↦ testedCharacteristic (p : Measure Ω)
      (fun ω ↦ unitTorusKernelQuadratic
        (unitTorusObservedDistribution W m strength ε hm (M.realInverse C ε) ω).2 f) 1)
      cutoffFilter (𝓝 (testedCharacteristic (p : Measure Ω)
        (fun ω ↦ unitTorusKernelQuadratic (unitTorusGaussianKernel W W' (beta strength) m hm ω) f) 1))
    simp_rw [unitTorusObservedDistribution_kernelQuadratic,
      testedCharacteristic_unitTorusGaussianKernel_quadratic]
    exact hDiagonal f
  · dsimp only
    intro n t ht
    change Tendsto (fun ε ↦ charFun
      (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t)
      cutoffFilter (𝓝 (charFun (vectorLaw M.limitLaw M.continuous_coordinate n : Measure _) t))
    simp_rw [M.original_phase C, M.limit_phase t hstrength hcrit]
    exact hMixed n t ht

abbrev UnitTorusStrongJointDistribution :=
  UnitTorusStrongNoiseDual × UnitTorusStrongKernelDual

local instance : MeasurableSpace UnitTorusStrongJointDistribution :=
  borel UnitTorusStrongJointDistribution

local instance : BorelSpace UnitTorusStrongJointDistribution := ⟨rfl⟩

/-- The same joint convergence in the product strong duals, equipped with
the Borel sigma-algebra of the strong topology. -/
theorem canonicalStrongLaw_tendsto_of_physical_phases
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (hDiagonal : CanonicalDiagonalPhaseConvergence (strength := strength) hm φ W W' hind C)
    (hMixed : CanonicalMixedPhaseConvergence (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter
      (fun ε ↦ continuous_unitTorusStrongDistribution.measurable.comp (M.measurable_observed C ε))
      (continuous_unitTorusStrongDistribution.measurable.comp M.measurable_limit) :=
  (canonicalLaw_tendsto_of_physical_phases hm φ W W' hind hstrength hcrit C hDiagonal hMixed).map
    continuous_unitTorusStrongDistribution

/-- Estimates along the four phase comparisons, using the cumulants of the
effective observations and the physical original phase in each direction. -/
structure CanonicalPhysicalPhaseInputs (C : ℝ → ℝ) where
  diagonal : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∀ f : UnitTorusRapidCoefficientSpace,
      let q := unitTorusRapidPhysicalProbe m hm f
      PhaseInput (p : Measure Ω) cutoffFilter (fun ε ↦ testedCharacteristic (p : Measure Ω)
        (fun ω ↦ normalizedMatrix m strength ε hm (M.realInverse C ε ω) q.test q.test) 1)
        (jointVariance (beta strength) 0 q.greenTest)
  mixed : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      PhaseInput (p : Measure Ω) cutoffFilter (fun ε ↦ testedCharacteristic (p : Measure Ω)
        (fun ω ↦ ∑ j : Fin n, t j * (W.evaluate (M.probe j).noiseTest ω +
          normalizedMatrix m strength ε hm (M.realInverse C ε ω) (M.probe j).test (M.probe j).test)) 1)
        (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

theorem CanonicalPhysicalPhaseInputs.diagonal_tendsto
    {C : ℝ → ℝ} (h : CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C)
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) :
    CanonicalDiagonalPhaseConvergence (strength := strength) hm φ W W' hind C := by
  unfold CanonicalDiagonalPhaseConvergence
  dsimp only
  intro f
  have hb := beta_properties hstrength hcrit
  rw [gaussianProbe_characteristic W W' hind hb.1 hb.2.1]
  exact (h.diagonal f).tendsto

theorem CanonicalPhysicalPhaseInputs.mixed_tendsto
    {C : ℝ → ℝ} (h : CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C) :
    CanonicalMixedPhaseConvergence (strength := strength) hm φ W W' hind C := by
  unfold CanonicalMixedPhaseConvergence
  dsimp only
  intro n t ht
  exact (h.mixed n t ht).tendsto

/-- Weak convergence of the canonical fields from the actual-cumulant and
comparison inputs for the physical probes. -/
theorem canonicalLaw_tendsto_of_physical_phase_inputs
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (h : CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter (M.measurable_observed C) M.measurable_limit :=
  canonicalLaw_tendsto_of_physical_phases hm φ W W' hind hstrength hcrit C
    (h.diagonal_tendsto hm φ W W' hind hstrength hcrit) (h.mixed_tendsto hm φ W W' hind)

/-- The conditional phase comparison proof also yields convergence in the
strong duals of the rapid Fourier test spaces. -/
theorem canonicalStrongLaw_tendsto_of_physical_phase_inputs
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (C : ℝ → ℝ)
    (h : CanonicalPhysicalPhaseInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    PAM4D.ConvergesInLaw p cutoffFilter
      (fun ε ↦ continuous_unitTorusStrongDistribution.measurable.comp (M.measurable_observed C ε))
      (continuous_unitTorusStrongDistribution.measurable.comp M.measurable_limit) :=
  (canonicalLaw_tendsto_of_physical_phase_inputs hm φ W W' hind hstrength hcrit C h).map
    continuous_unitTorusStrongDistribution

/-- The counterterm chosen by shooting is used in the almost-sure inverse
and in the joint strong-dual law, under the physical phase comparison
inputs for that tuned counterterm. -/
theorem canonical_counterterm_and_strong_law_of_physical_phase_inputs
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
        (fun ε ↦ continuous_unitTorusStrongDistribution.measurable.comp (M.measurable_observed C ε))
        (continuous_unitTorusStrongDistribution.measurable.comp M.measurable_limit) := by
  obtain ⟨ν, hν, γ, hγ, hBudget⟩ := exists_common_budget hstrength hcrit
  choose C hC using fun ε : ℝ ↦ (tuning ν γ ε).exists_tuned
  have hTuned : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε) := fun ε _ ↦ hC ε
  exact ⟨ν, γ, C, hν, hγ, hBudget, hTuned,
    fun _ hε ↦ canonicalLawData_inverse hm φ W W' hind hstrength C hε,
    canonicalStrongLaw_tendsto_of_physical_phase_inputs hm φ W W' hind hstrength hcrit C
      (hPhases ν hν γ hγ hBudget C hTuned)⟩

end
end FixedMass
