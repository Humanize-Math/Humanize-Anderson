import FixedMass.PhysicalCoupledPoissonCumulantInputs

/-! Only the moments at sufficiently small cutoffs are needed by the
terminal continuation argument. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalEventualCumulants_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure EffectiveTestEventualCumulantLimits {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (effective : ι → Ω → ℝ) (variance : ℝ) where
  integrable_effective : ∀ᶠ i in l, ∀ k : ℕ, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

private noncomputable def momentExtension {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (effective : ι → Ω → ℝ) (i : ι) : Ω → ℝ := by
  classical
  exact if ∀ k : ℕ, Integrable (fun ω ↦ effective i ω ^ k) P then effective i else fun _ ↦ 0

def EffectiveTestEventualCumulantLimits.toTerminalContinuation
    {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} {m : ℝ} {hm : 0 < m} {originalComplex : ι → ℂ} {v : ℝ}
    (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
    (hg : ∀ᶠ i in l, 0 < g i) (hg₀ : Tendsto g l (𝓝 0))
    (s : Finset J) (f : J → UnitTorusL2) (offset : ι → Ω → ℝ)
    (hOffset : ∀ i, Measurable (offset i))
    (a : ι → ℝ)
    (ha : ∀ᶠ i in l, ∀ ω ∈ data.good i,
      let K := cutoffGreen m (data.τ i) hm (data.τ_pos i)
      let S := terminalSmoothing data.α (data.τ i) data.α_nonneg (data.τ_pos i)
      ‖S * effectivePotential K (data.U i ω) * S‖ ≤ a i)
    (hSquare : Tendsto (fun i ↦ (g i)⁻¹ * a i ^ 2) l (𝓝 0))
    (hTail : Tendsto (fun i ↦
      (g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (data.τ i) (f j)‖) l (𝓝 0))
    (hCompare : Tendsto (fun i ↦ originalComplex i-data.nonrealPhase g s f offset i) l (𝓝 0))
    (h : EffectiveTestEventualCumulantLimits P l (data.effectiveObservation g s f offset) v) :
    PhaseContinuationInput P l originalComplex v := by
  classical
  let F := data.effectiveObservation g s f offset
  let E := momentExtension P F
  have hE : E =ᶠ[l] F := h.integrable_effective.mono fun i hi ↦ by
    change ∀ k : ℕ, Integrable (fun ω ↦ F i ω ^ k) P at hi
    simp only [E,momentExtension,if_pos hi]
  have hC (k : ℕ) : (fun i ↦ realTestedCumulant P (F i) k) =ᶠ[l]
      (fun i ↦ realTestedCumulant P (E i) k) := hE.symm.mono fun _ hi ↦ by simp only [hi]
  refine PhaseScreeningEffectiveInput.toTerminalContinuation data g hg hg₀ s f offset hOffset {
    screeningError := fun i ↦ ‖originalComplex i-data.nonrealPhase g s f offset i‖
    screening := Eventually.of_forall fun _ ↦ le_rfl
    screening_rate := tendsto_zero_iff_norm_tendsto_zero.mp hCompare
    effective := E
    terminalError := data.terminalComparisonError g s f a
    terminalGood := data.good
    measurable_terminalGood := data.measurable_good
    terminal := ?_
    terminal_rate := data.terminalComparisonError_tendsto g s f hTail hSquare
    terminal_bad_rate := data.bad_rate
    measurable_effective := ?_
    integrable_effective := ?_
    first := h.first.congr' (hC 1)
    second := h.second.congr' (hC 2)
    higher := fun k hk ↦ (h.higher k hk).congr' (hC k) }
  · filter_upwards [hg,data.τ_mass,data.estimates,ha,hE] with i hgi hiMass hi hiA hEi
    refine ⟨?_,fun ω hω ↦ ?_⟩
    · unfold TerminalOperatorInput.terminalComparisonError
      have hInv := inv_nonneg.mpr hgi.le
      have hD := data.D_nonneg
      positivity
    · rw [hEi]
      obtain ⟨hU,hS,hR⟩ := hi ω hω
      exact data.abs_realObservation_sub_effectiveObservation_le g s f offset i ω hω hgi
        hiMass ⟨hU,hS,hR,hiA ω hω⟩
  · intro i
    by_cases hi : ∀ k : ℕ, Integrable (fun ω ↦ F i ω ^ k) P
    · simpa only [E,momentExtension,if_pos hi] using data.measurable_effectiveObservation g s f offset hOffset i
    · simp only [E,momentExtension,if_neg hi]
      exact measurable_const
  · intro i k
    by_cases hi : ∀ k : ℕ, Integrable (fun ω ↦ F i ω ^ k) P
    · simpa only [E,momentExtension,if_pos hi] using hi k
    · simpa only [E,momentExtension,if_neg hi] using (integrable_const ((0 : ℝ)^k) : Integrable _ P)

def CanonicalTerminalRoughInput.continuationOfEventualCumulants
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} {hm : 0 < m} {strength : ℝ} {originalComplex : ℝ → ℂ} {v : ℝ}
    (data : CanonicalTerminalRoughInput P m hm strength) (hstrength : 0 < strength)
    (s : Finset J) (f : J → UnitTorusL2) (offset : ℝ → Ω → ℝ) (hOffset : ∀ i, Measurable (offset i))
    (hNative : ∀ j, ∃ F : C(UnitTorus, ℂ), torusInitialDataL2 F = f j ∧
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hCompare : Tendsto (fun i ↦ originalComplex i-data.operator.nonrealPhase (coupling strength) s f offset i)
      cutoffFilter (𝓝 0))
    (h : EffectiveTestEventualCumulantLimits P cutoffFilter
      (data.operator.effectiveObservation (coupling strength) s f offset) v) :
    PhaseContinuationInput P cutoffFilter originalComplex v := by
  have hg := coupling_eventually_pos_real_cutoff hstrength
  have hScale : Tendsto (fun ε ↦ (coupling strength ε)⁻¹ * data.operator.τ ε ^ 5) cutoffFilter (𝓝 0) := by
    refine (tendsto_terminalTime_fifth_over_coupling strength).congr' ?_
    filter_upwards [data.time] with ε hε
    rw [hε]
  exact EffectiveTestEventualCumulantLimits.toTerminalContinuation data.operator (coupling strength) hg
    (coupling_tendsto_real_cutoff_zero strength) s f offset hOffset
    (fun ε ↦ data.roughConstant * (finalRadius (logCutoff ε))⁻¹ ^ 2 *
      roughThreshold strength (logCutoff ε) data.roughPower)
    data.smoothed_bound (tendsto_terminalRoughSquare_over_coupling hstrength data.roughConstant data.roughPower)
    (tendsto_terminalLowProjection_finite_native data.operator.τ (coupling strength) s f hNative 5
      (Eventually.of_forall data.operator.τ_pos) hg hScale) hCompare h

end
end FixedMass
