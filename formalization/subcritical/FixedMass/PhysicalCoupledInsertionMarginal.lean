import FixedMass.PhysicalCandidateOnlyObservable
import FixedMass.PhysicalCoupledRawScheduleLaw
import FixedMass.RegionalGaussianResampling
import FixedMass.ScreeningPhysicalFreshMarks

/-! The activation-weighted add-one phase evaluated in the locally
resampled experiment has exactly the nominal insertion marginal. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledInsertionMarginal_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalClampedScheduleInsertion {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) : ℂ :=
  let U := clampedScreeningInitial hB strength ε counterterm id measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  physicalCandidateOnlyInsertionObservable m hm (q (Fin.last n)) V σ g s f
    (((p.1,fun i ↦ p.2 i.castSucc),x),p.2 (Fin.last n))

theorem measurable_physicalClampedScheduleInsertion {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    Measurable (physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x) := by
  let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ))
    measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  have hP : Measurable (fun p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate) ↦
      fun i : Fin n ↦ p.2 i.castSucc) := measurable_pi_lambda _ fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd
  exact (measurable_physicalCandidateOnlyInsertionObservable m hm (q (Fin.last n)) V σ g s f).comp
    (((measurable_fst.prodMk hP).prodMk measurable_const).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd))

theorem physicalClampedScheduleInsertion_eq_of_sameEntries {J : Type*} {n : ℕ}
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2)
    (x : UnitTorus) (ξ : C(UnitTorus, ℂ)) (w w' : Fin (n+1) → UnitTorusCandidate)
    (hw : ∀ i, (w i).sameEntries (w' i)) :
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ,w) =
      physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ,w') := by
  let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ))
    measurable_id
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let p := (ξ,fun i : Fin n ↦ w i.castSucc)
  let p' := (ξ,fun i : Fin n ↦ w' i.castSucc)
  have hV (y : UnitTorus) : V.value (p,y) = V.value (p',y) := by
    dsimp only [V]
    rw [physicalScreeningOnProduct_eq_path]
    exact physicalScreeningPath_ofFn_eq_of_sameEntries m hm _ _ _ _ p p' (fun _ ↦ rfl)
      (fun i ↦ hw i.castSucc) (fun _ ↦ rfl) y
  exact physicalCandidateOnlyInsertionObservable_eq_of_sameEntries m hm (q (Fin.last n))
    V V σ g s f p p' x _ _ (hw (Fin.last n)) hV

theorem law_physicalClampedScheduleInsertion_after_raw_resampling
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {n : ℕ} (r : Fin (n+1) → ℝ≥0) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hε : 0 < ε) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (r i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (r i)
    let F := physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x
    ((P.prod Q).prod (M₀.prod M₁)).map
      (F ∘ Prod.map (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε)
        (physicalRawReplacementSchedule A S)) =
    ((P.map (φ.sample W ε)).prod M₁).map F := by
  intro M₀ M₁ F
  let noise := φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε
  have hF := measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x
  have hInv := physicalClampedScheduleInsertion_eq_of_sameEntries hB strength ε counterterm m hm q σ g s f x
  have h := map_physicalRawReplacementSchedule_independent_data_of_sameEntries
    (P.prod Q) noise (φ.measurable_sample _ ε) r A S hA hS F hF hInv
  rw [show (P.prod Q).map noise = P.map (φ.sample W ε) from
    φ.law_sample_after_outsideResampling W V hε Aᶜ hA.compl] at h
  exact h

end
end FixedMass
