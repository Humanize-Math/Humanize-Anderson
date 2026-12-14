import FixedMass.PhysicalCoupledDiluteCountLaw
import FixedMass.PhysicalCoupledRareIndependence
import FixedMass.ScreeningEnergyLaw

/-! Diluting the current stage does not change the inserted candidate's
pre-stage rarity, and stationarity moves its centre to zero. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledDiluteRare_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem measureReal_physicalClampedScheduleEnergy_dilute_eq_at_origin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength counterterm m L : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (v : ℝ≥0) (x : UnitTorus) :
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v i)
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    (P.prod M₁).real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) x (φ.sample W ε p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} =
      (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).real
        {p | screeningEnergy m hm (q (Fin.last n)) V p 0 < 5*(q (Fin.last n)).delta} := by
  intro M₁ U V
  let Z := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  let Z' := physicalScreeningOnProduct m hm Z (q ∘ Fin.castSucc)
  let T := φ.sample W ε
  have hT : Measurable T := φ.measurable_sample W ε
  have hReindex :
      Z'.reindex (Prod.map T (id : (Fin n → UnitTorusCandidate) → _)) (hT.prodMap measurable_id) = V :=
    physicalScreeningOnProduct_reindex m hm Z (q ∘ Fin.castSucc) T hT
  have hEnergy (p : Ω × (Fin n → UnitTorusCandidate)) :
      physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x (T p.1,p.2) =
        screeningEnergy m hm (q (Fin.last n)) V p x := by
    change screeningEnergy m hm (q (Fin.last n)) Z' (T p.1,p.2) x = _
    rw [← hReindex]
    unfold screeningEnergy
    rw [ScreeningPotentialSection.operator_reindex]
    rfl
  let S := {p | screeningEnergy m hm (q (Fin.last n)) V p x < 5*(q (Fin.last n)).delta}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_probe_screeningEnergy m hm (q (Fin.last n)) V x) measurable_const
  let M := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  let ν := poissonCandidates unitTorusMarkedCentreLaw (v*((q (Fin.last n)).poissonRate L))
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure _ _
  have hMP := measurePreserving_screeningLastJoin_dilute P L q v
  have hProj : MeasurePreserving (Prod.fst : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate → _)
      (M.prod ν) M := ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  let D := {p : Ω × (Fin (n+1) → UnitTorusCandidate) | physicalClampedScheduleEnergy hB strength ε counterterm m hm
    (q ∘ Fin.castSucc) (q (Fin.last n)) x (T p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta}
  have hDM : MeasurableSet D := measurableSet_lt
    ((measurable_physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) x).comp
        ((hT.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i ↦
          (measurable_pi_apply i.castSucc).comp measurable_snd))) measurable_const
  have hD : screeningLastJoin ⁻¹' D = Prod.fst ⁻¹' S := by
    ext p
    have h := screeningLastView_join p
    change physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (T (screeningLastView (screeningLastJoin p)).1.1,(screeningLastView (screeningLastJoin p)).1.2) <
      5*(q (Fin.last n)).delta ↔ _
    rw [h,hEnergy p.1]
    rfl
  change (P.prod M₁).real D = _
  rw [Measure.real_def,← hMP.measure_preimage hDM.nullMeasurableSet,hD,
    hProj.measure_preimage hS.nullMeasurableSet,← Measure.real_def]
  exact congrArg ENNReal.toReal (measure_physicalScreeningEnergy_lt_eq φ W m hm hB hε strength counterterm
    L (q ∘ Fin.castSucc) (q (Fin.last n)) x 0 (5*(q (Fin.last n)).delta))

end
end FixedMass
