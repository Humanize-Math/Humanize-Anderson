import FixedMass.PhysicalCoupledRareIndependence
import FixedMass.PoissonReferenceSpatial

/-! Factor the rare-event-weighted local reference energy in the exact
raw resampling experiment before integrating the insertion centre. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledReferenceFactor_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem integral_indicator_mul_reference_of_indepEnergy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) (hG₀ : ∀ p, 0 ≤ G p)
    (hInd : IndepFun F G μ) (a : ℝ) :
    let D := {p | F p < a}
    (∫ p, D.indicator G p ∂μ) = μ.real D*(∫ p, G p ∂μ) := by
  intro D
  let θ (p : Ω) := D.indicator (fun _ ↦ (1 : ℝ)) p
  let η (t : ℝ) := (Iio a).indicator (fun _ ↦ (1 : ℝ)) t
  have hη : Measurable η := measurable_const.indicator measurableSet_Iio
  have hEq : θ = η ∘ F := by
    funext p
    by_cases h : F p < a <;> simp [θ,η,D,h]
  have hD : MeasurableSet D := measurableSet_lt hF measurable_const
  have hθ : Measurable θ := measurable_const.indicator hD
  have hθ₀ (p : Ω) : 0 ≤ θ p := indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have hI : IndepFun θ G μ := by rw [hEq]; exact hInd.comp hη measurable_id
  have hPt (p : Ω) : D.indicator G p = θ p*G p := by
    by_cases hp : p ∈ D <;> simp [θ,hp]
  have hInt : (∫ p, θ p ∂μ) = μ.real D := integral_indicator_one hD
  simp_rw [hPt]
  have hMul := hI.integral_mul_of_nonneg hθ₀ hG₀ hθ.aemeasurable hG.aemeasurable
  change (∫ p, θ p*G p ∂μ) = _ at hMul
  rw [hMul,hInt]

set_option maxHeartbeats 1300000 in
theorem integral_rawReplacement_rare_mul_reference
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {N n : ℕ} (r : Fin N → ℝ≥0) (A : Set UnitTorus) (S : Fin N → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hε : 0 < ε) (hm : 0 < m)
    (q : Fin n → ScreeningRadius) (ι : Fin n → Fin N) (s : ScreeningRadius) (x : UnitTorus) (hWidth : 0 ≤ s.width)
    (hReach : Metric.closedBall x (s.width/2+screeningScheduleInputReach q+ε*φ.radius) ⊆ A)
    (G : Ω × (Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) → ℝ)
    (hG : Measurable G) (hG₀ : ∀ p, 0 ≤ G p) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)
    let μ := (P.prod Q).prod (M₀.prod M₁)
    let F (p : (Ω × Ξ) × ((Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) ×
      (Fin N → UnitTorusCandidate))) :=
      physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x
        (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,
          fun i ↦ physicalRawReplacementSchedule A S p.2 (ι i))
    let D := {p | F p < 5*s.delta}
    let Z (p : (Ω × Ξ) × ((Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) ×
      (Fin N → UnitTorusCandidate))) := G (p.1.1,p.2.1)
    (∫ p, D.indicator Z p ∂μ) = μ.real D*(∫ p, Z p ∂μ) := by
  intro M₀ M₁ μ F D Z
  let T₀ (i : Fin N) := poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
  let T₁ (i : Fin N) := poissonCandidates unitTorusMarkedCentreLaw (r i)
  letI : ∀ i, IsProbabilityMeasure (T₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (T₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure T₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure T₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P.prod Q).prod (M₀.prod M₁)))
  have hRaw := measurable_physicalRawReplacementSchedule A S hA hS
  have hFM : Measurable F :=
    (measurable_physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x).comp
      (((φ.measurable_sample _ ε).comp measurable_fst).prodMk (measurable_pi_lambda _ fun i ↦
        (measurable_pi_apply (ι i)).comp (hRaw.comp measurable_snd)))
  have hZM : Measurable Z := hG.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hInd : IndepFun F Z μ := indepFun_physicalClampedScheduleEnergy_after_raw_resampling
    φ W V r A S hA hB strength ε counterterm m hε hm q ι s x hWidth hReach G hG
  exact integral_indicator_mul_reference_of_indepEnergy hFM hZM (fun _ ↦ hG₀ _) hInd (5*s.delta)

end
end FixedMass
