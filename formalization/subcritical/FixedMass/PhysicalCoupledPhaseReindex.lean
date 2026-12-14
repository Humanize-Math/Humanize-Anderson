import FixedMass.PhysicalCoupledDiluteCountLaw
import FixedMass.PhysicalPoissonPhaseStages
import FixedMass.ScreeningPathLaw

/-! Passing from the white-noise sample space to the observed
mollified field preserves both the phase and the rare-count tail. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledPhaseReindex_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurePreserving_physicalSchedule_reindex_noise
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ξ) (hT : Measurable T)
    (ν : Measure (Fin n → UnitTorusCandidate)) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.map T id) (P.prod ν) ((P.map T).prod ν) := by
  letI : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SFinite ν := inferInstance
  exact (⟨hT,rfl⟩ : MeasurePreserving T P (P.map T)).prod (MeasurePreserving.id ν)

set_option maxHeartbeats 1300000 in
theorem measureReal_physicalScheduleRareCandidateCount_map_noise
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ξ) (hT : Measurable T)
    (ν : Measure (Fin n → UnitTorusCandidate)) [IsProbabilityMeasure ν]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ξ) (q : Fin n → ScreeningRadius)
    (r k : ℝ) (E : Set UnitTorus) (hE : MeasurableSet E) :
    ((P.map T).prod ν).real {p | k < physicalScheduleRareCandidateCount m hm U q r E p} =
      (P.prod ν).real {p | k < physicalScheduleRareCandidateCount m hm (U.reindex T hT) q r E p} := by
  let D := {p | k < physicalScheduleRareCandidateCount m hm U q r E p}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_physicalScheduleRareCandidateCount m hm U q r hE)
  have hT' := measurePreserving_physicalSchedule_reindex_noise P T hT ν
  change ((P.map T).prod ν).real D = _
  rw [Measure.real_def,← hT'.measure_preimage hD.nullMeasurableSet]
  congr 2
  ext p
  change k < physicalScheduleRareCandidateCount m hm U q r E (T p.1,p.2) ↔ _
  rw [← physicalScheduleRareCandidateCount_reindex_noise m hm U q r E T hT p]
  rfl

theorem measureReal_physicalScheduleRareCandidateCount_dilute_map_noise_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ξ) (hT : Measurable T)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ξ) (q : Fin (n+1) → ScreeningRadius)
    (L r k : ℝ) (E : Set UnitTorus) (hE : MeasurableSet E) {w : ℝ≥0} (hw : w ≤ 1) :
    ((P.map T).prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L w i))).real
      {p | k < physicalScheduleRareCandidateCount m hm U q r E p} ≤
      (physicalScreeningProductLaw P L q).real {p | k < physicalScheduleRareCandidateCount m hm (U.reindex T hT) q r E p} := by
  let ν (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L w i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  have h := measureReal_physicalScheduleRareCandidateCount_map_noise P T hT (Measure.pi ν) m hm U q r k E hE
  exact h.trans_le (measureReal_physicalScheduleRareCandidateCount_dilute_nominal P L m hm (U.reindex T hT)
    q r k hE hw)

set_option maxHeartbeats 1300000 in
theorem physicalSchedulePhase_map_noise
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ξ) (hT : Measurable T)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ξ) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) :
    letI : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map hT.aemeasurable
    physicalSchedulePhase (P.map T) m hm U q σ g s f L =
      physicalSchedulePhase P m hm (U.reindex T hT) q σ g s f L := by
  let N (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  let ν := Measure.pi N
  letI : ∀ i, IsProbabilityMeasure (N i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure N
  let S := physicalScreeningOnProduct m hm U q
  let F (p : Ξ × (Fin n → UnitTorusCandidate)) :=
    physicalScreeningPhaseReadout m hm σ g s f (S.operator p)
  have hF : Measurable F := by
    have hR := measurable_terminalShiftedInverse_of_apply m hm σ S.operator S.bound_nonneg
      S.operator_norm_le S.operator_measurable
    unfold F physicalScreeningPhaseReadout
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ ↦
      (innerSL ℂ (f i)).measurable.comp (hR.apply_continuousLinearMap (f i))
  have hMP := measurePreserving_physicalSchedule_reindex_noise P T hT ν
  have hU := physicalScreeningOnProduct_reindex m hm U q T hT
  have hEq (p : Ω × (Fin n → UnitTorusCandidate)) :
      (physicalScreeningOnProduct m hm (U.reindex T hT) q).operator p = S.operator (T p.1,p.2) := by
    rw [← hU,ScreeningPotentialSection.operator_reindex]
    rfl
  unfold physicalSchedulePhase
  simp_rw [hEq]
  change (∫ p, F p ∂(P.map T).prod ν) = ∫ p, F (T p.1,p.2) ∂P.prod ν
  rw [← hMP.map_eq]
  exact integral_map hMP.measurable.aemeasurable hF.aestronglyMeasurable

end
end FixedMass
