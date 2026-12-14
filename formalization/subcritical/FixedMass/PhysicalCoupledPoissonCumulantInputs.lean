import FixedMass.PhysicalCoupledPoissonCanonicalRough
import FixedMass.QuadraticTightnessTerminalApproximation

/-! Once the physical screening comparison is proved, only the genuine
cumulants of the literal terminal observable have to be supplied. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCumulantInputs_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure EffectiveTestCumulantLimits {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (effective : ι → Ω → ℝ) (variance : ℝ) where
  integrable_effective : ∀ i k, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

def EffectiveTestCumulantLimits.toPhaseScreeningCumulantInput
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {O T : ι → ℂ} {effective : ι → Ω → ℝ} {variance : ℝ}
    (h : EffectiveTestCumulantLimits P l effective variance)
    (hCompare : Tendsto (fun i ↦ O i-T i) l (𝓝 0)) : PhaseScreeningCumulantInput P l O T effective variance where
  screeningError := fun i ↦ ‖O i-T i‖
  screening := Eventually.of_forall fun _ ↦ le_rfl
  screening_rate := tendsto_zero_iff_norm_tendsto_zero.mp hCompare
  integrable_effective := h.integrable_effective
  first := h.first
  second := h.second
  higher := h.higher

def canonicalTerminalDiagonalEffectiveCumulantLimits
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (data : TerminalOperatorInput (P : Measure Ω) cutoffFilter m hm) (f : UnitTorusRapidCoefficientSpace) : Prop :=
  let q := unitTorusRapidPhysicalProbe m hm f
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ q.test
  let off := diagonalTerminalOffset (p := P) (strength := strength) hm W f
  EffectiveTestCumulantLimits (P : Measure Ω) cutoffFilter
    (data.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) 0 q.greenTest)

def canonicalTerminalMixedEffectiveCumulantLimits
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (data : TerminalOperatorInput (P : Measure Ω) cutoffFilter m hm)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : Prop :=
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let F := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
  let off := mixedTerminalOffset (p := P) (strength := strength) hm φ W W' hind t
  EffectiveTestCumulantLimits (P : Measure Ω) cutoffFilter
    (data.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

def canonicalTerminalCumulantInputs_of_screening_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (counterterm : ℝ → ℝ) (rough : CanonicalTerminalRoughInput (P : Measure Ω) m hm strength)
    (hDiag : ∀ f : UnitTorusRapidCoefficientSpace, Tendsto
      (fun ε ↦ canonicalOriginalDiagonalComplexPhase P W φ m hm strength counterterm f ε -
        rough.operator.nonrealPhase (coupling strength) Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
          (diagonalTerminalOffset (p := P) (strength := strength) hm W f) ε) cutoffFilter (𝓝 0))
    (hMixed : ∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) → Tendsto
      (fun ε ↦ canonicalOriginalComplexPhase P W W' hind φ m hm strength counterterm t ε -
        rough.operator.nonrealPhase (coupling strength) Finset.univ
          (weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t)
          (mixedTerminalOffset (p := P) (strength := strength) hm φ W W' hind t) ε) cutoffFilter (𝓝 0))
    (hDC : ∀ f, canonicalTerminalDiagonalEffectiveCumulantLimits (strength := strength) hm W rough.operator f)
    (hMC : ∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) →
      canonicalTerminalMixedEffectiveCumulantLimits (strength := strength) hm φ W W' hind rough.operator t) :
    CanonicalTerminalCumulantInputs (strength := strength) hm φ W W' hind counterterm := by
  refine ⟨rough,?_,?_⟩
  · intro f
    exact EffectiveTestCumulantLimits.toPhaseScreeningCumulantInput (hDC f) (hDiag f)
  · intro n t ht
    exact EffectiveTestCumulantLimits.toPhaseScreeningCumulantInput (hMC t ht) (hMixed t ht)

end
end FixedMass
