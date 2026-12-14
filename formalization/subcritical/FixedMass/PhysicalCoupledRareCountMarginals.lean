import FixedMass.PhysicalCoupledResidualEnvelope
import FixedMass.PhysicalRareCountReordering
import FixedMass.PhysicalCoupledRawMarkProjection

/-! The two actual geometric rare counts have their literal nominal
marginals, including candidate multiplicity after regional resampling. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRareCountMarginals_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScheduleRareCandidateCount_eq_grouped
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω) (w : Fin n → UnitTorusCandidate) (A : Set UnitTorus) :
    physicalScheduleRareCandidateCount m hm U q r E
      (p,fun i ↦ appendCandidates (restrictCandidates (Prod.fst ⁻¹' A) (w i),restrictCandidates (Prod.fst ⁻¹' A)ᶜ (w i))) =
      physicalScheduleRareCandidateCount m hm U q r E (p,w) := by
  let D : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let w' (i : Fin n) := appendCandidates (restrictCandidates D (w i),restrictCandidates Dᶜ (w i))
  apply physicalScheduleRareCandidateCount_eq_of_reordering m hm U q r E p w' w
  · exact fun i H ↦ exists_groupedCandidates_iff D (w i) H
  · intro i H
    unfold w'
    rw [sum_appendCandidates_eq,sum_restrictCandidates_eq_sum_indicator,
      sum_restrictCandidates_eq_sum_indicator,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (w i).2 j ∈ D <;> simp [h]

set_option maxHeartbeats 1300000 in
theorem law_physicalScheduleRareCandidateCount_after_raw_resampling
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {n : ℕ} (rate : Fin n → ℝ≥0) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hε : 0 < ε) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (hE : MeasurableSet E) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let U := clampedScreeningInitial hB strength ε counterterm
      (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let F := physicalScheduleRareCandidateCount m hm U q r E
    ((P.prod Q).prod (M₀.prod M₁)).map
      (F ∘ Prod.map (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε)
        (physicalRawReplacementSchedule A S)) =
    ((P.map (φ.sample W ε)).prod M₁).map F := by
  intro M₀ M₁ U F
  let noise := φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε
  have hF := measurable_physicalScheduleRareCandidateCount m hm U q r hE
  have hInv (x : C(UnitTorus, ℂ)) (w : Fin n → UnitTorusCandidate) :
      F (x,fun i ↦ appendCandidates
        (restrictCandidates (Prod.fst ⁻¹' A) (w i),restrictCandidates (Prod.fst ⁻¹' A)ᶜ (w i))) = F (x,w) :=
    physicalScheduleRareCandidateCount_eq_grouped m hm U q r E x w A
  have h := map_physicalRawReplacementSchedule_independent_data_of_grouping
    (P.prod Q) noise (φ.measurable_sample _ ε) rate A S hA hS F hF hInv
  rw [show (P.prod Q).map noise = P.map (φ.sample W ε) from
    φ.law_sample_after_outsideResampling W V hε Aᶜ hA.compl] at h
  exact h

end
end FixedMass
