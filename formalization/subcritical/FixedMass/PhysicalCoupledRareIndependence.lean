import FixedMass.PhysicalCoupledGaussianInside
import FixedMass.PhysicalCoupledRawScheduleLaw
import FixedMass.ScreeningRegionByScale

/-! The inserted-point energy in the actual replacement experiment is
a function of the independent replacement inputs in its geometric reach. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRareIndependence_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalClampedScheduleEnergy {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (s : ScreeningRadius) (x : UnitTorus) (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) : ℝ :=
  let U := clampedScreeningInitial hB strength ε counterterm id measurable_id
  screeningEnergy m hm s (physicalScreeningOnProduct m hm U q) p x

set_option maxHeartbeats 850000 in
theorem measurable_probe_screeningEnergy {X : Type*} [MeasurableSpace X]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection X) (x : UnitTorus) :
    Measurable (fun p ↦ screeningEnergy m hm q U p x) := by
  change Measurable ((fun p : X × UnitTorus ↦ screeningEnergy m hm q U p.1 p.2) ∘
    (fun p : X ↦ (p,x)))
  exact (measurable_screeningEnergy m hm q U).comp (measurable_prodMk_right (y := x))

set_option maxHeartbeats 1500000 in
theorem measurable_physicalClampedScheduleEnergy {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (s : ScreeningRadius) (x : UnitTorus) :
    Measurable (physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x) := by
  unfold physicalClampedScheduleEnergy
  exact measurable_probe_screeningEnergy m hm s _ x

set_option maxHeartbeats 1300000 in
theorem ae_physicalClampedScheduleEnergy_after_raw_resampling_eq_fresh
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {N n : ℕ} (r : Fin N → ℝ≥0) (A : Set UnitTorus) (S : Fin N → Set UnitTorus) (hA : MeasurableSet A)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hε : 0 < ε) (hm : 0 < m)
    (q : Fin n → ScreeningRadius) (ι : Fin n → Fin N) (s : ScreeningRadius) (x : UnitTorus) (hWidth : 0 ≤ s.width)
    (hReach : Metric.closedBall x (s.width/2+screeningScheduleInputReach q+ε*φ.radius) ⊆ A) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)
    let F := physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x
    (fun p ↦ F (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,
      fun i ↦ physicalRawReplacementSchedule A S p.2 (ι i))) =ᵐ[(P.prod Q).prod (M₀.prod M₁)]
      fun p ↦ F (φ.sample V ε p.1.2,fun i ↦ p.2.2 (ι i)) := by
  intro M₀ M₁ F
  let τ := s.width/2
  let R := τ+screeningScheduleInputReach q
  have hτ : 0 ≤ τ := div_nonneg hWidth (by norm_num)
  have hR : 0 ≤ R := add_nonneg hτ (Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg)
  have hF := φ.sample_eq_replacement_inside_resampling W V hε x hR A hA hReach
  let T₀ (i : Fin N) := poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
  let T₁ (i : Fin N) := poissonCandidates unitTorusMarkedCentreLaw (r i)
  letI : ∀ i, IsProbabilityMeasure (T₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (T₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure T₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure T₁
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF] with p hp
  let ζ := φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1
  let ξ := φ.sample V ε p.1.2
  let w (i : Fin n) := physicalRawReplacementSchedule A S p.2 (ι i)
  let w' (i : Fin n) := p.2.2 (ι i)
  let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ))
    measurable_id
  let U' := physicalScreeningOnProduct m hm U q
  have hVal (y : UnitTorus) (hy : y ∈ Metric.closedBall x R) : U.value (ζ,y) = U.value (ξ,y) := by
    have h := hp y hy
    change ζ y = ξ y at h
    simp [U,clampedScreeningInitial,ScreeningPotentialSection.initial,clampedPotential,h]
  have hLocal (i : Fin n) :
      (restrictCandidates (screeningCentreRegion x (τ+screeningScheduleCentreReach q i)) (w i)).sameEntries
        (restrictCandidates (screeningCentreRegion x (τ+screeningScheduleCentreReach q i)) (w' i)) := by
    apply sameEntries_restrict_groupedCandidates_of_subset
    intro p hp
    change p.1 ∈ A
    apply hReach
    have hNear : p.1 ∈ Metric.closedBall x (τ+screeningScheduleCentreReach q i) := hp
    exact Metric.closedBall_subset_closedBall
      ((add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) τ).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg))) hNear
  change screeningEnergy m hm s U' (ζ,w) x = screeningEnergy m hm s U' (ξ,w') x
  exact screeningEnergy_eq_of_agree m hm s U' U' (ζ,w) (ξ,w') x
    (physicalScreeningOnProduct_eq_on_ball_of_sameEntries m hm U U q (ζ,w) (ξ,w') x τ hLocal hVal)

set_option maxHeartbeats 1600000 in
/-- Independence in the actual doubly marked experiment, with the
original reference observable allowed to depend on its whole sample. -/
theorem indepFun_physicalClampedScheduleEnergy_after_raw_resampling
    {Ω Ξ Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {N n : ℕ} (r : Fin N → ℝ≥0) (A : Set UnitTorus) (S : Fin N → Set UnitTorus) (hA : MeasurableSet A)
    {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hε : 0 < ε) (hm : 0 < m)
    (q : Fin n → ScreeningRadius) (ι : Fin n → Fin N) (s : ScreeningRadius) (x : UnitTorus) (hWidth : 0 ≤ s.width)
    (hReach : Metric.closedBall x (s.width/2+screeningScheduleInputReach q+ε*φ.radius) ⊆ A)
    (G : Ω × (Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) → Y) (hG : Measurable G) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)
    let F := physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x
    IndepFun (fun p ↦ F (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,
        fun i ↦ physicalRawReplacementSchedule A S p.2 (ι i)))
      (fun p ↦ G (p.1.1,p.2.1)) ((P.prod Q).prod (M₀.prod M₁)) := by
  intro M₀ M₁ F
  let T₀ (i : Fin N) := poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
  let T₁ (i : Fin N) := poissonCandidates unitTorusMarkedCentreLaw (r i)
  letI : ∀ i, IsProbabilityMeasure (T₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (T₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure T₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure T₁
  let μ := (P.prod Q).prod (M₀.prod M₁)
  let D (p : Ξ × (Fin N → UnitTorusCandidate)) := F (φ.sample V ε p.1,fun i ↦ p.2 (ι i))
  have hD : Measurable D := (measurable_physicalClampedScheduleEnergy hB strength ε counterterm m hm q s x).comp
    (((φ.measurable_sample V ε).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply (ι i)).comp measurable_snd))
  have hSwap := poissonConditioning_measurePreserving_swap_middle P M₀ Q M₁
  let e (p : (Ω × Ξ) × ((Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) ×
      (Fin N → UnitTorusCandidate))) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have he : MeasurePreserving e μ ((P.prod M₀).prod (Q.prod M₁)) := hSwap
  have hLeft : Measurable (G ∘ Prod.fst ∘ e) := hG.comp (measurable_fst.comp he.measurable)
  have hRight : Measurable (D ∘ Prod.snd ∘ e) := hD.comp (measurable_snd.comp he.measurable)
  have hInd : IndepFun (G ∘ Prod.fst ∘ e) (D ∘ Prod.snd ∘ e) μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hLeft.aemeasurable hRight.aemeasurable).mpr
    change μ.map (Prod.map G D ∘ e) =
      (μ.map ((G ∘ Prod.fst) ∘ e)).prod (μ.map ((D ∘ Prod.snd) ∘ e))
    rw [← Measure.map_map (hG.prodMap hD) he.measurable,
      ← Measure.map_map (hG.comp measurable_fst) he.measurable,
      ← Measure.map_map (hD.comp measurable_snd) he.measurable, he.map_eq,
      ← Measure.map_prod_map _ _ hG hD,
      ← Measure.map_map hG measurable_fst, ← Measure.map_map hD measurable_snd,
      Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  have hAE := ae_physicalClampedScheduleEnergy_after_raw_resampling_eq_fresh
    φ W V r A S hA hB strength ε counterterm m hε hm q ι s x hWidth hReach
  exact hInd.symm.congr hAE.symm (EventuallyEq.refl _ _)

end
end FixedMass
