import FixedMass.QuadraticTightnessModifiedBoundary
import FixedMass.QuadraticTightnessNativeAssembly

/-!
# Canonical assembly from the terminal operator and its good event

The original and modified real-axis comparisons are derived for the
physical phases. A single terminal perturbation determines both modified
inverse versions for every test.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The operator-level terminal estimates shared by all test directions. -/
structure TerminalOperatorInput {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (m : ℝ) (hm : 0 < m) where
  U : ι → Ω → UnitTorusOperator
  measurable_U : ∀ i u, Measurable (fun ω ↦ U i ω u)
  U_bound : ι → ℝ
  U_bound_nonneg : ∀ i, 0 ≤ U_bound i
  norm_U_le : ∀ i ω, ‖U i ω‖ ≤ U_bound i
  symmetric_U : ∀ i ω x y, ⟪U i ω x,y⟫_ℂ = ⟪x,U i ω y⟫_ℂ
  τ : ι → ℝ
  τ_pos : ∀ i, 0 < τ i
  τ_mass : ∀ᶠ i in l, τ i * m ≤ 1
  α : ℝ
  α_nonneg : 0 ≤ α
  α_le : α ≤ 1 / 2
  D : ℝ
  D_nonneg : 0 ≤ D
  good : ι → Set Ω
  measurable_good : ∀ i, MeasurableSet (good i)
  bad_rate : Tendsto (fun i ↦ (P (good i)ᶜ).toReal) l (𝓝 0)
  estimates : ∀ᶠ i in l, ∀ ω ∈ good i,
    let K := cutoffGreen m (τ i) hm (τ_pos i)
    let T := terminalSmoothing α (τ i) α_nonneg (τ_pos i)
    IsUnit (1 - U i ω * K) ∧ ‖T * effectivePotential K (U i ω) * T‖ ≤ m / 4 ∧
      ‖screenedInverse m (τ i) hm (τ_pos i) (U i ω)‖ ≤ D * τ i

section TerminalPhases

variable {Ω ι I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
variable {m : ℝ} {hm : 0 < m}
variable (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
variable (s : Finset I) (f : I → UnitTorusL2) (offset : ι → Ω → ℝ)

def TerminalOperatorInput.realObservation (i : ι) (ω : Ω) : ℝ :=
  (g i)⁻¹ * (terminalTrace s f
    (terminalAuxiliaryInverse m (data.τ i) hm (data.τ_pos i) (data.U i) (data.good i) ω)).re +
    offset i ω

def TerminalOperatorInput.nonrealPhase (i : ι) : ℂ :=
  ∫ ω, Complex.exp ((((g i)⁻¹ : ℝ) : ℂ) * terminalTrace s f
    (terminalShiftedInverse m hm ((g i) ^ 2) (data.U i ω)) * Complex.I +
    (offset i ω : ℂ) * Complex.I) ∂P

theorem TerminalOperatorInput.measurable_realObservation
    (hOffset : ∀ i, Measurable (offset i)) (i : ι) :
    Measurable (data.realObservation g s f offset i) :=
  (measurable_const.mul (Complex.continuous_re.measurable.comp
    ((continuous_terminalTrace s f).measurable.comp
      (measurable_terminalAuxiliaryInverse_of_apply m (data.τ i) hm (data.τ_pos i)
        (data.U i) (data.U_bound_nonneg i) (data.norm_U_le i)
        (data.measurable_U i) (data.measurable_good i))))).add (hOffset i)

theorem TerminalOperatorInput.modifiedBoundary_tendsto [IsProbabilityMeasure P]
    (hOffset : ∀ i, Measurable (offset i)) (hG : ∀ᶠ i in l, 0 < g i)
    (hG₀ : Tendsto g l (𝓝 0)) :
    Tendsto (fun i ↦ ‖data.nonrealPhase g s f offset i -
      testedCharacteristic P (data.realObservation g s f offset i) 1‖) l (𝓝 0) :=
  tendsto_terminal_modified_boundary_sub_zero s f data.U data.U_bound data.U_bound_nonneg data.norm_U_le
    data.measurable_U data.symmetric_U
    offset hOffset data.α_nonneg data.α_le hm data.D_nonneg data.τ data.τ_pos data.τ_mass
    g hG hG₀ data.good data.measurable_good data.bad_rate data.estimates

end TerminalPhases

/-- The screening and effective-potential estimates left after constructing
both physical boundary comparisons. -/
structure PhaseScreeningEffectiveInput {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (originalComplex modifiedComplex : ι → ℂ)
    (modifiedReal : ι → Ω → ℝ) (variance : ℝ) where
  screeningError : ι → ℝ
  screening : ∀ᶠ i in l, ‖originalComplex i - modifiedComplex i‖ ≤ screeningError i
  screening_rate : Tendsto screeningError l (𝓝 0)
  effective : ι → Ω → ℝ
  terminalError : ι → ℝ
  terminalGood : ι → Set Ω
  measurable_terminalGood : ∀ i, MeasurableSet (terminalGood i)
  terminal : ∀ᶠ i in l, 0 ≤ terminalError i ∧ ∀ ω ∈ terminalGood i,
    |modifiedReal i ω - effective i ω| ≤ terminalError i
  terminal_rate : Tendsto terminalError l (𝓝 0)
  terminal_bad_rate : Tendsto (fun i ↦ (P (terminalGood i)ᶜ).toReal) l (𝓝 0)
  measurable_effective : ∀ i, Measurable (effective i)
  integrable_effective : ∀ i k, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

def PhaseScreeningEffectiveInput.toTerminalContinuation
    {Ω ι I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} {m : ℝ} {hm : 0 < m} {originalComplex : ι → ℂ} {v : ℝ}
    (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
    (hG : ∀ᶠ i in l, 0 < g i) (hG₀ : Tendsto g l (𝓝 0))
    (s : Finset I) (f : I → UnitTorusL2) (offset : ι → Ω → ℝ)
    (hOffset : ∀ i, Measurable (offset i))
    (h : PhaseScreeningEffectiveInput P l originalComplex (data.nonrealPhase g s f offset)
      (data.realObservation g s f offset) v) :
    PhaseContinuationInput P l originalComplex v where
  modifiedComplex := data.nonrealPhase g s f offset
  modifiedReal := data.realObservation g s f offset
  effective := h.effective
  screeningError := h.screeningError
  modifiedBoundaryError := fun i ↦ ‖data.nonrealPhase g s f offset i -
    testedCharacteristic P (data.realObservation g s f offset i) 1‖
  terminalError := h.terminalError
  terminalGood := h.terminalGood
  screening := h.screening
  modified_boundary := Eventually.of_forall fun _ ↦ le_rfl
  measurable_modifiedReal := data.measurable_realObservation g s f offset hOffset
  measurable_terminalGood := h.measurable_terminalGood
  terminal := h.terminal
  screening_rate := h.screening_rate
  modified_rate := data.modifiedBoundary_tendsto g s f offset hOffset hG hG₀
  terminal_rate := h.terminal_rate
  terminal_bad_rate := h.terminal_bad_rate
  measurable_effective := h.measurable_effective
  integrable_effective := h.integrable_effective
  first := h.first
  second := h.second
  higher := h.higher

section CanonicalTerminal

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

def diagonalTerminalOffset (f : UnitTorusRapidCoefficientSpace) (ε : ℝ) (ω : Ω) : ℝ :=
  let q := unitTorusRapidPhysicalProbe m hm f
  W.evaluate 0 ω + originalResolventCentering m hm strength ε (Finset.univ : Finset (Fin 1))
    (fun _ ↦ 1) (fun _ ↦ q.test)

def mixedTerminalOffset {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (ω : Ω) : ℝ :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  W.evaluate (M.noiseDirection t) ω + originalResolventCentering m hm strength ε Finset.univ t
    (fun i ↦ (M.probe i).test)

def weightedTerminalTest {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) : UnitTorusL2 :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  (Real.sqrt (t i) : ℂ) • (M.probe i).test

theorem terminalTrace_weightedTerminalTest {n : ℕ}
    (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ i, 0 ≤ t i) (R : UnitTorusOperator) :
    terminalTrace Finset.univ (weightedTerminalTest (strength := strength) hm φ W W' hind t) R =
      ∑ i : Fin n, (t i : ℂ) *
        ⟪((unitTorusCanonicalLawData p m hm strength φ W W' hind).probe i).test,
          R (((unitTorusCanonicalLawData p m hm strength φ W W' hind).probe i).test)⟫_ℂ := by
  unfold terminalTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [weightedTerminalTest, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (ht i)]

def canonicalTerminalDiagonalInput
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) (f : UnitTorusRapidCoefficientSpace) : Type _ :=
  let q := unitTorusRapidPhysicalProbe m hm f
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ q.test
  let off := diagonalTerminalOffset (strength := strength) hm W f
  PhaseScreeningEffectiveInput (p : Measure Ω) cutoffFilter
    (canonicalOriginalDiagonalComplexPhase p W φ m hm strength C f)
    (operator.nonrealPhase (coupling strength) Finset.univ F off)
    (operator.realObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) 0 q.greenTest)

def canonicalTerminalMixedInput
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : Type _ :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let F := weightedTerminalTest (strength := strength) hm φ W W' hind t
  let off := mixedTerminalOffset (strength := strength) hm φ W W' hind t
  PhaseScreeningEffectiveInput (p : Measure Ω) cutoffFilter
    (canonicalOriginalComplexPhase p W W' hind φ m hm strength C t)
    (operator.nonrealPhase (coupling strength) Finset.univ F off)
    (operator.realObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))


def canonicalPhaseContinuationInputs_of_terminalComparison
    (C : ℝ → ℝ) (hstrength : 0 < strength)
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (diagonal : ∀ f : UnitTorusRapidCoefficientSpace,
      canonicalTerminalDiagonalInput (strength := strength) hm φ W operator C f)
    (mixed : ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      canonicalTerminalMixedInput (strength := strength) hm φ W W' hind operator C t) :
    CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C := by
  letI : IsProbabilityMeasure (p : Measure Ω) := p.2
  have hg := coupling_eventually_pos_real_cutoff hstrength
  have hg₀ := coupling_tendsto_real_cutoff_zero strength
  refine ⟨?_, ?_⟩
  · intro f
    exact PhaseScreeningEffectiveInput.toTerminalContinuation (P := (p : Measure Ω))
      operator (coupling strength) hg hg₀
      Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
      (diagonalTerminalOffset (strength := strength) hm W f)
      (fun _ ↦ (W.measurable_evaluate 0).add measurable_const) (diagonal f)
  ·
    dsimp only
    intro n t ht
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    exact PhaseScreeningEffectiveInput.toTerminalContinuation (P := (p : Measure Ω))
      operator (coupling strength) hg hg₀
      Finset.univ (weightedTerminalTest (strength := strength) hm φ W W' hind t)
      (mixedTerminalOffset (strength := strength) hm φ W W' hind t)
      (fun _ ↦ (W.measurable_evaluate (M.noiseDirection t)).add measurable_const) (mixed n t ht)

/-- A single terminal perturbation supplies the comparison problems for every
diagonal and nonnegative mixed test of a tuned counterterm. -/
def CanonicalTerminalPhaseInputs (C : ℝ → ℝ) : Type _ :=
  Σ operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm,
    (∀ f : UnitTorusRapidCoefficientSpace,
      canonicalTerminalDiagonalInput (strength := strength) hm φ W operator C f) ×
    (∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      canonicalTerminalMixedInput (strength := strength) hm φ W W' hind operator C t)

/-- Canonical joint convergence in the actual native derivative-based
strong duals, from the terminal-good, screening and effective-potential
estimates for the counterterm selected by shooting. -/
theorem canonical_counterterm_and_native_strong_law_of_terminal_comparison
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (hPhases : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
      CanonicalTerminalPhaseInputs (strength := strength) hm φ W W' hind C) :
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
  canonical_counterterm_and_native_strong_law_of_phase_continuation hm φ W W' hind
    hstrength hcrit tuning (fun ν hν γ hγ hBudget C hC ↦
      let h := hPhases ν hν γ hγ hBudget C hC
      canonicalPhaseContinuationInputs_of_terminalComparison hm φ W W' hind C hstrength
        h.1 h.2.1 h.2.2)

end CanonicalTerminal
end
end FixedMass
