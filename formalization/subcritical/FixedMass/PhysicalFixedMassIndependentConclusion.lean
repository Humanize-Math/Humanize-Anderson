import FixedMass.PhysicalFixedMassIndependentMean

/-! The tuned counterterm, original inverse and limiting native joint law
require just the original white-noise probability space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance independentConclusion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance independentConclusion_nativeMeasurable : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance independentConclusion_nativeBorel : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem canonical_counterterm_and_native_strong_law_of_independent_copy_continuation_history
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m δ strength a α ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2)
    (hα : 0 < α) (hαmax : α ≤ 1/4) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
      (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t))
    (hData : ∀ B₀ D₀, 0 < B₀ → 0 < D₀ → ∃ cRough > 0,
      GeometricTerminalUnmarkedSelectionData (fixedMassIndependentCopyProbability P) φ
        (fixedMassProductFirstWhiteNoise P W) hm ha hα δ strength ν cRough k₀ B₀ D₀) :
    ∃ (C : ℝ → ℝ),
      (∃ (B D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c),
        physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ p ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (φ.sample W ε p))
          (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε p))) ∧
      Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
        (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)) := by
  let Q := fixedMassIndependentCopyProbability P
  let V := fixedMassProductFirstWhiteNoise P W
  let V' := fixedMassProductIndependentWhiteNoise P W
  have hπ : MeasurePreserving Prod.fst (Q : Measure (Ω × Ω)) (P : Measure Ω) :=
    whiteNoise_measurePreserving_prod_fst _ _
  obtain ⟨C,⟨B,D,c,hD,hc,hZero⟩,_,hLaw⟩ :=
    canonical_counterterm_and_native_strong_law_of_chosen_unmarked_continuation_history
      Q φ V V' (fixedMassProductWhiteNoise_indepFun P W) hm hδ hδSmall hStrength hCrit ha haδ
      hα hαmax hk₀ e hν hγ hBudget hData
  have hZero' : physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C :=
    (physicalTerminalCountertermAtZero_whiteNoise_pullback hπ φ W hm hc ha hD B δ strength C).mp hZero
  have hConvergence : Tendsto (fixedMassCanonicalObservedNativeLaw Q φ V hm strength C) cutoffFilter
      (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)) := hLaw
  have hObs : fixedMassCanonicalObservedNativeLaw Q φ V hm strength C =ᶠ[cutoffFilter]
      fixedMassCanonicalObservedNativeLaw P φ W hm strength C := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact fixedMassCanonicalObservedNativeLaw_pullback hπ φ W hm strength C hε
  exact ⟨C,⟨B,D,c,hD,hc,hZero'⟩,fun _ hε ↦ ae_fixedMassCanonical_inverse φ W hm hStrength C hε,
    hConvergence.congr' hObs⟩

end FixedMass
