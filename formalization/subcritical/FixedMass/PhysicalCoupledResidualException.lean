import FixedMass.PhysicalCoupledResidualMarginals

/-! The two genuine count marginal tails and the Gaussian-coordinate
tail bound the exceptional set in the raw contour experiment. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualException_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalResidual_exception_tail_of_nominal
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    {n : ℕ} (rate : Fin n → ℝ≥0) (S : Fin n → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin n → ScreeningRadius) (E : Set UnitTorus) (hE : MeasurableSet E)
    {L : ℝ} (hL : 0 ≤ L) (N Vmax T₀ : ℝ) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let v := ((‖c‖^2)⁻¹).toNNReal
    let P₀ := (P.prod Q).map U
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    let F := physicalScheduleRareCandidateCount m hm
      (clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id) q r E
    let Z₀ := F ∘ physicalResidualOriginalSample d
    let Z₁ := F ∘ physicalResidualReplacementSample d A S
    let X (p : PhysicalResidualScheduleInput n) := p.1.2
    let Exceptional := poissonContourScoreExceptional X Z₀ Z₁ L N
    0 < (v : ℝ) → (v : ℝ) ≤ Vmax →
    ((P.map (φ.sample W ε)).prod M₁).real {p | N < F p} ≤ T₀ →
    MeasurableSet Exceptional ∧
      μ.real Exceptional ≤ 2*Real.exp (-(L^2/(2*Vmax)))+2*T₀ ∧
      ∀ {c₀ c₁ : ℝ}, 0 ≤ c₁ → ∀ p ∉ Exceptional,
        physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E p ≤
          L/(v : ℝ)+c₀+c₁*(2*N) := by
  intro U c d v P₀ M₀ M₁ μ F Z₀ Z₁ X Exceptional hv hVmax hTail
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT).aemeasurable
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  have hFM : Measurable F := measurable_physicalScheduleRareCandidateCount m hm _ q r hE
  have hZ₀ : Measurable Z₀ := hFM.comp (measurable_physicalResidualOriginalSample d)
  have hZ₁ : Measurable Z₁ := hFM.comp (measurable_physicalResidualReplacementSample d A S hA hS)
  have hX : Measurable X := measurable_fst.snd
  have hLawX : μ.map X = gaussianReal 0 v := by
    change μ.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst]
    simp [μ,Measure.map_fst_prod,Measure.map_snd_prod]
  obtain ⟨hLaw₀,hLaw₁⟩ := law_physicalResidual_rare_count_marginals φ W V hε hr A T hA hT hVol
    rate S hS hB strength counterterm m hm q E hE
  let E₀ := Ioi N
  have hE₀ : MeasurableSet E₀ := measurableSet_Ioi
  let nominal := (P.map (φ.sample W ε)).prod M₁
  have hTail' : (nominal.map F).real E₀ ≤ T₀ := by
    rw [Measure.real_def,Measure.map_apply hFM hE₀]
    exact hTail
  have hz₀ : μ.real {p | N < Z₀ p} ≤ T₀ := by
    change μ.real (Z₀ ⁻¹' E₀) ≤ _
    rw [Measure.real_def,← Measure.map_apply hZ₀ hE₀]
    exact (show (μ.map Z₀).real E₀ ≤ T₀ from hLaw₀.symm ▸ hTail')
  have hz₁ : μ.real {p | N < Z₁ p} ≤ T₀ := by
    change μ.real (Z₁ ⁻¹' E₀) ≤ _
    rw [Measure.real_def,← Measure.map_apply hZ₁ hE₀]
    exact (show (μ.map Z₁).real E₀ ≤ T₀ from hLaw₁.symm ▸ hTail')
  have hException := measureReal_poissonContourScoreExceptional_le hX hLawX hv hVmax hL hz₀ hz₁
  refine ⟨measurableSet_poissonContourScoreExceptional hX hZ₀ hZ₁ L N, hException.trans_eq (by ring),?_⟩
  intro c₀ c₁ hc₁ p hp
  exact poissonContourScore_le_on_good_set v.coe_nonneg hc₁ hp

end
end FixedMass
