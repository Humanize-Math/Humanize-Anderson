import FixedMass.PhysicalCandidateLastIntensity
import FixedMass.ScreeningPathLaw

/-! Identification of the nominal counted law with a diluted last
draw, on the original white-noise space or its mollified image. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledDiluteCountLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalPrefixDilutedRate {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (L : ℝ) (w : ℝ≥0) :
    Fin (n+1) → ℝ≥0 := Fin.snoc (fun i ↦ (q i.castSucc).poissonRate L) (w*(q (Fin.last n)).poissonRate L)

theorem measurePreserving_screeningLastView_of_rates
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [SFinite P] (rate : Fin (n+1) → ℝ≥0) :
    let ν (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
    MeasurePreserving screeningLastView (P.prod (Measure.pi ν))
      ((P.prod (Measure.pi fun i : Fin n ↦ ν i.castSucc)).prod (ν (Fin.last n))) := by
  intro ν
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw (rate i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ UnitTorusCandidate) (Fin.last n)
  let M := Measure.pi (fun i : Fin n ↦ ν i.castSucc)
  let N := ν (Fin.last n)
  have he : MeasurePreserving e (Measure.pi ν) (N.prod M) := by
    simpa only [e,N,M,Fin.succAbove_last_apply] using (measurePreserving_piFinSuccAbove ν (Fin.last n))
  have hSplit : MeasurePreserving (Prod.swap ∘ e) (Measure.pi ν) (M.prod N) :=
    Measure.measurePreserving_swap.comp he
  have hLift : MeasurePreserving (Prod.map id (Prod.swap ∘ e))
      (P.prod (Measure.pi ν)) (P.prod (M.prod N)) :=
    (MeasurePreserving.id P).prod hSplit
  have h := ((measurePreserving_prodAssoc P M N).symm _).comp hLift
  convert h using 1
  funext p
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext i
      exact congrArg p.2 ((Fin.succAbove_last_apply i).symm)
  · rfl

theorem measurePreserving_screeningLastJoin_dilute
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [SFinite P] (L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) (w : ℝ≥0) :
    MeasurePreserving screeningLastJoin
      ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
        (poissonCandidates unitTorusMarkedCentreLaw (w*((q (Fin.last n)).poissonRate L))))
      (P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L w i))) := by
  have h := measurePreserving_screeningLastView_of_rates P (physicalPrefixDilutedRate q L w)
  have hView : MeasurePreserving screeningLastView
      (P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L w i)))
      ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
        (poissonCandidates unitTorusMarkedCentreLaw (w*((q (Fin.last n)).poissonRate L)))) := by
    simpa only [physicalPrefixDilutedRate,physicalScreeningProductLaw,Fin.snoc_last,Fin.snoc_castSucc,comp_apply] using h
  refine ⟨measurable_screeningLastJoin,?_⟩
  rw [← hView.map_eq,Measure.map_map measurable_screeningLastJoin measurable_screeningLastView,
    show screeningLastJoin ∘ screeningLastView = id from funext screeningLastJoin_view,Measure.map_id]

set_option maxHeartbeats 1300000 in
theorem physicalScheduleRareCandidateCount_reindex_noise
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (T : Ξ → Ω) (hT : Measurable T) (p : Ξ × (Fin n → UnitTorusCandidate)) :
    physicalScheduleRareCandidateCount m hm (U.reindex T hT) q r E p =
      physicalScheduleRareCandidateCount m hm U q r E (T p.1,p.2) := by
  unfold physicalScheduleRareCandidateCount
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold physicalLastRareCandidateCount physicalRareCandidateCount
  have hSec := physicalScreeningOnProduct_reindex m hm U (physicalStagePrefix q i ∘ Fin.castSucc) T hT
  rw [← hSec]
  apply Finset.sum_congr rfl
  intro j hj
  unfold screeningEnergy
  rw [ScreeningPotentialSection.operator_reindex]
  rfl

theorem measureReal_physicalScheduleRareCandidateCount_dilute_nominal
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (r t : ℝ) {E : Set UnitTorus} (hE : MeasurableSet E) {w : ℝ≥0} (hw : w ≤ 1) :
    (P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L w i))).real
        {p | t < physicalScheduleRareCandidateCount m hm U q r E p} ≤
      (physicalScreeningProductLaw P L q).real {p | t < physicalScheduleRareCandidateCount m hm U q r E p} := by
  let D := {p | t < physicalScheduleRareCandidateCount m hm U q r E p}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_physicalScheduleRareCandidateCount m hm U q r hE)
  rw [Measure.real_def,← (measurePreserving_screeningLastJoin_dilute P L q w).measure_preimage hD.nullMeasurableSet]
  exact measureReal_physicalScheduleRareCandidateCount_dilute_last_le P L m hm U q r t hE hw

end
end FixedMass
